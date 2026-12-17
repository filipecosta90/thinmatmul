import AddressPriceFinal
import SeedRaster

/-! Materialize both funded registers as mixed-radix instructions.
Select the exposed digit at each stamp directly from the recorded job.
No access to the adaptive policy is needed to execute a row. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
namespace ThinMatmul.LiveChart.Cost
open PackedBranch (Job Dots Shapes Plan)
open LiveCap (Site Marked Stamp)
open LiveCap.Inventory
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
open Adaptive (cfg)
open Cascade.Compile (Poly)
variable {n d s N I m : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}
    {es : List Stamp} {X Y Z W : Type}


structure Program {X Y : Type} (e : X ≃ Y) where
  out : X ≃ Y
  fee : ℕ
  law : out = e

namespace Program
variable {e : X ≃ Y} {f : Y ≃ Z}
def reverse (v : Program e) : Program e.symm := ⟨v.out.symm,v.fee,congrArg _ v.law⟩
def next (v : Program e) (w : Program f) : Program (e.trans f) :=
  ⟨v.out.trans w.out,v.fee+w.fee+1,by rw [v.law,w.law]⟩
def both {f : Z ≃ W} (v : Program e) (w : Program f) : Program (e.prodCongr f) :=
  ⟨v.out.prodCongr w.out,v.fee+w.fee+1,by rw [v.law,w.law]⟩
def code {p : ℕ} (a : Address.Code e p) : Program e := ⟨a.run.1,a.run.2,a.correct.1⟩
end Program

structure Room (u : Site n d s jobs V) (N : ℕ) : Prop where
  roots : s ≤ 2*N
  banks : LiveCap.Inventory.windows n u.chunk ≤ 2*N
  digits : Address.DeckOK N (stamps n u.chunk)

theorem fit (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (space : 2^(n*d) ≤ N) : Room u N := by
  obtain ⟨_,r,_,w,t⟩ := Address.Build.bounds (q:=q) (z:=z) (V:=V) (n:=n) (N:=N)
    u.hs ⟨d,u,mark,space⟩
  rw [LiveCap.Inventory.interval_eq u mark] at w t
  exact ⟨r,w,t⟩

def choose (s : ℕ) : (es : List Stamp) → List Job → Deck s es → Deck s es → Deck s es
  | [],_,_,_ => ()
  | _::_,[],x,_ => x
  | _::l,j::js,x,y =>
    (if j.batch.held = 2 then x.1 else y.1,choose s l js x.2 y.2)

theorem choose_ok (ord : List.Forall₂ (LiveCap.Fits (cfg n z)) es jobs) (x y : Deck s es) :
    choose s es jobs x y = chooseDeck z s es x y := by
  induction ord with
  | nil => rfl
  | cons e t ih =>
    rw [choose,chooseDeck,ih];simp only [second_iff e];rfl

def woven (ord : List.Forall₂ (LiveCap.Fits (cfg n z)) es jobs) (s : ℕ) :
    Program (weave z s es) :=
  let f := fun x : Deck s es × Deck s es =>
    (choose s es jobs x.1 x.2,choose s es jobs x.2 x.1)
  have e : f = (weave z s es).toFun := by
    funext v
    dsimp only [f];rw [choose_ok ord,choose_ok ord];rfl
  have ok : Function.LeftInverse f f := by
    rw [e];exact (weave z s es).left_inv
  ⟨⟨f,f,ok,ok⟩, 8*(s+1)*(es.length+1),Equiv.ext (congrFun e)⟩

def take (a : Room u N) (i : Fin 3) : Program (takeTwo u i) :=
  let r := Program.code (Address.Build.stocked_ok u i a.roots a.banks a.digits)
  r.reverse.next (show Program (rejoin (A:=Extra u i) (B:=Stock u) (C:=Auxiliary u)) from
    ⟨rejoin,1,rfl⟩)

def openPair (a : Room u N) (mark : Marked (cfg n z) u.chunk q) : Program (opening u z) :=
  let v := take a 2
  let w := take a 1
  let k := woven (es:=stamps n u.chunk) (n:=n) (z:=z) mark.ordered s
  let out := (v.out.prodCongr w.out).trans
    ((Equiv.prodProdProdComm ..).trans ((k.out.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans
        ((Equiv.refl _).prodCongr (rejoin.trans
          ((Equiv.refl _).prodCongr w.out.symm))))))
  ⟨out,v.fee+2*w.fee+k.fee+12,by
    unfold out;rw [v.law,w.law,k.law];rfl⟩

def auxiliary (a : Room u N) : Address.Code (LiveChart.reserve u) (2*Address.reserve N + 32) := by
  have b := Address.Build.numeral_banks n a.roots a.banks
  apply Address.Code.up ((((Address.Code.id _).pairing b).pairing b).seq (.fin _))
  unfold Address.reserve;omega

open MultiState (Shape)

def serialNumber (u : Site n d s jobs V) (I : ℕ) (F : Shapes s) :=
  LiveCap.Inventory.pair (LiveCap.Inventory.pair (LiveCap.Inventory.pair
    (Equiv.refl (Fin I)) (LiveChart.reserve u)) (Equiv.refl (Fin (u.kept 1))))
    (LiveCap.Inventory.tuple s (w:=Shape.x ∘ F) (Z:=fun i => Fin ((F i).x))
       (fun _ => Equiv.refl _))

def number (a : Room u N) (I : ℕ) (F : Shapes s) :
    Address.Code (serialNumber u I F) (2*Address.reserve N + Address.rows N + 64) := by
  apply Address.Code.up ((((Address.Code.id _).pairing (auxiliary a)).pairing (.id _)).pairing
    (Address.Build.numeral_fields (Shape.x ∘ F) a.roots))
  omega

def openRows (a : Room u N) (I : ℕ) (mark : Marked (cfg n z) u.chunk q) :
    Program (openingRows u I F z) :=
  let t := openPair a mark
  let g := Program.code (number a I F)
  let v : Bare u I F ≃ (Fin (u.kept 2) × Fin (u.kept 1)) × (Fin I × Fields (Shape.x ∘ F)) :=
    ⟨fun x => ((x.2.1,x.2.2.1),x.1,x.2.2.2),
      fun x => (x.2.1,x.1.1,x.1.2,x.2.2),fun _ => rfl,fun _ => rfl⟩
  let w : ((Extra u 2 × Auxiliary u) × Fin (u.kept 1)) × (Fin I × Fields (Shape.x ∘ F)) ≃
      ((Fin I × (Extra u 2 × Auxiliary u)) × Fin (u.kept 1)) × Fields (Shape.x ∘ F) :=
    ⟨fun x => (((x.2.1,x.1.1),x.1.2),x.2.2),
      fun x => ((x.1.1.2,x.1.2),x.1.1.1,x.2),fun _ => rfl,fun _ => rfl⟩
  ⟨(v.trans (t.out.prodCongr (Equiv.refl _))).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (w.trans g.out))),
    t.fee+g.fee+8,by rw [t.law,g.law];rfl⟩

def openFee (N : ℕ) :=
  8*Address.reserve N + Address.rows N + 8*(2*N+1)*(N^20+1)+256

theorem open_bound (a : Room u N) (I : ℕ) (mark : Marked (cfg n z) u.chunk q) :
    (openRows a I mark).fee ≤ openFee N := by
  have e : 8*(s+1)*((stamps n u.chunk).length+1) ≤ 8*(2*N+1)*(N^20+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ a.roots))
      (Nat.succ_le_succ a.digits.1)
  have h (i : Fin 3) := (Address.Build.stocked_ok u i a.roots a.banks a.digits).correct.2
  have b := (number a I F).correct.2
  have one := h 1
  have two := h 2
  simp only [openRows,openPair,woven,take,Program.next,Program.reverse,Program.code,openFee]
  omega

end ThinMatmul.LiveChart.Cost
