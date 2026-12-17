import Adaptive
import LiveDeck

/-! A common address space at each clock cut. One copy of the
glyphs is used on the held dot. The other copies are untouched.
At a window boundary only the shared axes are renewed. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
variable {k : ℕ} {e : Stamp} {es : List Stamp}
  {a : RunClock.Config} {u : Method (K hm) j}

structure Shelf (s n k : ℕ) (es : List Stamp) (v : ℕ) where
  P : Type
  addrP : Numeral P
  w : Fin s → ℕ
  addr : Bank P (Pending s n k es) w v

instance Shelf.finite {k v : ℕ} {es : List Stamp} (x : Shelf s n k es v) : Fintype x.P :=
  Fintype.ofEquiv (Fin x.addrP.size) x.addrP.code.symm

abbrev Board (s n k : ℕ) (es : List Stamp) (V : Dots) :=
  ∀ i, Shelf s n k es (V i)

/-- A new window exchanges the current tuple of widths for a fresh
one. The old tuple is retained among the untouched addresses. -/
def pop :
    Pending s n (k+1) es ≃ Fields (baseWidths n s) × Pending s n k es where
  toFun x := (x.2 0,x.1,fun i => x.2 i.succ)
  invFun x := (x.2.1,Fin.cases x.1 x.2.2)
  left_inv _ := Prod.ext rfl (funext (Fin.cases rfl (fun _ => rfl)))
  right_inv _ := rfl

def renew (x : Shelf s n (k+1) es v) : Shelf s n k es v where
  P := x.P × Fields x.w
  addrP := x.addrP.prod (Numeral.fields x.w)
  w := baseWidths n s
  addr := refresh x.addr pop

def start (x : Site n d s jobs V) (hk : windows n x.chunk = k+1) :
    Board s n k (stamps n x.chunk) x.kept := fun i =>
  let eq := Equiv.cast (congrArg (fun l => Pending s n l (stamps n x.chunk)) hk.symm)
  let C : (Extra x i × Fields (baseWidths n s) × Pending s n k (stamps n x.chunk)) ≃ Fin (x.kept i) :=
    (Equiv.prodCongr (Equiv.refl (Extra x i)) (pop.symm.trans eq)).trans (stocked x i)
  ⟨Extra x i,Numeral.spare x i,baseWidths n s,(Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..)).trans C⟩

/-- When the current job acts on another dot, none of this dot's
exposed digits is read. Put that entire digit tuple into the
passive coordinates of the next state. -/
def park (x : Shelf s n k (e::es) v) {v' : ℕ} (eq : v' = v) : Shelf s n k es v' where
  P := x.P × (Fin s → (glyph e).Slot)
  addrP := x.addrP.prod (Numeral.pi s (Numeral.move (glyph e)))
  w := x.w
  addr :=
    let r : ((x.P × (Fin s → (glyph e).Slot)) × Pending s n k es × Fields x.w) ≃
        x.P × Pending s n k (e::es) × Fields x.w :=
      ⟨fun y => (y.1.1,((y.1.2,y.2.1.1),y.2.1.2),y.2.2),
        fun y => ((y.1,y.2.1.1.1),(y.2.1.1.2,y.2.1.2),y.2.2),fun _ => rfl,fun _ => rfl⟩
    (r.trans x.addr).trans (finCongr eq.symm)

structure Match (a : RunClock.Config) (e : Stamp) (u : Method (K hm) j) : Prop where
  stamp : Fits a e j
  basic : Routed.Basic u
  second : u.second = e.2.1
  parameter : u.n = e.1.u-1

variable (x : Board s n k (e::es) V) (l : Layout s j) (h : Rank j.batch)
  (r : Match a e u)

def slot (r : Match a e u) : Pending s n k (e::es) ≃ (Fin s → Glyph u) × Pending s n k es :=
  openDigit s n k es r.stamp r.second r.parameter

def play : Frame (K hm) j V :=
  let X := x j.batch.held
  step l u X.w X.addrP.code (Numeral.pending s n k es).code X.addr (slot r)

def changed : Shelf s n k es ((play x l r).leave l h j.batch.held) :=
  let X := x j.batch.held
  { P := Returned X.P l u h
    addrP := X.addrP.prod ((Numeral.pi l.t (Numeral.digit u.second u.n u.pos)).prod
      (Numeral.fields (fun i => width u.second (Split.bits l.active h i) u.n)))
    w := exitWidths l u X.w h
    addr := carry l u X.w X.addrP.code (Numeral.pending s n k es).code X.addr (slot r) h }

def advance : Board s n k es ((play x l r).leave l h) := by
  intro i
  by_cases hi : i = j.batch.held
  · subst i
    exact changed x l h r
  · exact park (x i) (by simp only [Frame.leave,PackedBranch.place,hi,↓reduceIte])

theorem held_advance :
    advance x l h r j.batch.held = changed x l h r := by
  simp [advance]

theorem active_width (i : Fin j.batch.s) :
    (advance x l h r j.batch.held).w (l.position i) =
      ReaderSwap.next u.second (Split.bits l.active h i) u.n
        (rounded u.second u.n ((x j.batch.held).w (l.position i))) := by
  rw [held_advance]
  exact active_eq l u _ h i

theorem passive_width (i : Fin l.t) :
    (advance x l h r j.batch.held).w (l.split.pos (.inr i)) =
      (x j.batch.held).w (l.split.pos (.inr i)) := by
  rw [held_advance]
  exact passive_eq l u _ h i

theorem other_width (i : Fin 3) (ne : i ≠ j.batch.held) :
    (advance x l h r i).w = (x i).w := by
  simp [advance,ne,park]

theorem play_pays (hn : 513 ≤ n) (few : s ≤ 2*n^5) (small : j.p+1 ≤ n^2)
    (low : ∀ i, n^91 ≤ (x j.batch.held).w i) :
    Pays n j V ((play x l r).leave l h) :=
  step_pays l u _ _ _ _ _ hn few small low h

theorem play_ready (hn : 513 ≤ n) (small : j.p+1 ≤ n^2)
    (high : ∀ i, (x j.batch.held).w i ≤ n^94) :
    ∀ i, (play x l r).widths i ≤ n^94 ∧
      Routed.Heights (n^29) (play x l r).method ((play x l r).widths i) :=
  fun i => ⟨high (l.position i),r.basic.heights hn small _⟩

end
end ThinMatmul.LiveCap.Inventory
