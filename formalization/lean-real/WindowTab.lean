import TrialScan
import SeedView

/-! A probe is a list cell inspection, an address comparison, a sparse-row
or port query, a coefficient coordinate read, or an output word. The
cost of producing a coefficient or a port required by such a query is
separate. Tables below use list scans for both directions of a schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.BudgetTransfer.Flat.Tabulate
open SmoothOrders IntegralAlgebra Layer WindowPower
open Sweep.Trial (Run)
variable {A B S : Type} {n d m P t b : ℕ}

def rows (l : List A) (f : A → B) (g : ∀ i, Run (f i) t) :
    Run (l.map f) (l.length*(t+8)) := by
  let u := l.map (fun i => (g i).out)
  exact ⟨(u.map Prod.fst,(u.map Prod.snd).sum + 8*l.length),
    by simp only [u,List.map_map,Function.comp_def,Run.ok], by
      dsimp only
      have h := Cascade.Compile.sum_bounded u Prod.snd (K:=t) (by
        intro z hz
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
        exact (g i).paid)
      rw [show u.length = l.length from List.length_map _] at h
      rw [Nat.mul_add,Nat.mul_comm _ 8]
      exact Nat.add_le_add_right h _⟩

theorem table_ext {a b : Table n A} (h : a.entries = b.entries) : a=b := by
  cases a; cases b; congr

def fill (f : Fin n → A) (g : ∀ i, Run (f i) t) : Run (tab f) (n*(t+12)) := by
  let u := rows (List.finRange n) f g
  have ok : u.out.1 = (tab f).entries := u.ok.trans (by simp only [tab,List.ofFn_eq_map])
  exact ⟨(⟨u.out.1,by rw [ok];exact (tab f).len⟩,u.out.2+4*n),by
    apply table_ext
    exact ok,by
      dsimp only
      have h := u.paid.trans (Nat.mul_le_mul_right _ (List.length_finRange (n:=n)).le)
      rw [show t+12=t+8+4 by omega,Nat.mul_add n (t+8) 4,Nat.mul_comm 4 n]
      exact Nat.add_le_add_right h _⟩

variable [DecidableEq S] (s : Schedule S) (nd : s.entries.Nodup)

/-- Numbering a scheduled element uses the first matching cell. -/
def locate (x : S) : Run (enum s nd x) (2*s.size+4) :=
  let y := addr s x
  ⟨(y,2*(y.val+1)+4),rfl,Nat.add_le_add_right (Nat.mul_le_mul_left _ y.isLt) _⟩

/-- Read the corresponding cell of a schedule by walking down the list. -/
def fetch (i : Fin s.size) : Run ((enum s nd).symm i) (s.size+1) :=
  ⟨(s.entries.get i,i.val+1),rfl,Nat.add_le_add_right i.isLt.le 1⟩

def coeff (x : E m) : Run (pack (m:=m) x) (Fourier.rank (orders m)*14) :=
  fill (fun i => (tower m).D.coord i x) (t:=2) (fun _ => ⟨(_,2),rfl,le_rfl⟩)

def lineFee (b a : ℕ) := 2*b+4+a*14+8

def entry (z : S × E m) : Run (enum s nd z.1,pack (m:=m) z.2)
    (lineFee s.size (Fourier.rank (orders m))) :=
  let i := locate s nd z.1
  let c := coeff (m:=m) z.2
  ⟨((i.out.1,c.out.1),i.out.2+c.out.2+8),by simp only [i.ok,c.ok],
    Nat.add_le_add_right (Nat.add_le_add i.paid c.paid) _⟩

def rowFee (b a P : ℕ) := (P+1)*(lineFee b a+8) + b + 12

def line (f : Step (E m) S P) (i : Fin s.size) :
    Run (compress (m:=m) (changeSlots (enum s nd) f i))
      (rowFee s.size (Fourier.rank (orders m)) P) := by
  let y := fetch s nd i
  let r := f y.out.1
  let h := entry (m:=m) s nd r.main
  let g := fun z : S × E m => (enum s nd z.1,pack (m:=m) z.2)
  let v := rows r.extra g (entry (m:=m) s nd)
  have u : v.out.1.length ≤ P := by rw [v.ok,List.length_map];exact r.fit
  refine ⟨(⟨h.out.1,v.out.1,u⟩,h.out.2+v.out.2+y.out.2+10),?_,?_⟩
  · dsimp only
    simp only [h.ok,v.ok,changeSlots,compress,Row.map,r,g,y.ok,List.map_map,Function.comp_def]
  · have a := h.paid
    have v' := v.paid.trans (Nat.mul_le_mul_right _ r.fit)
    have d := y.paid
    dsimp only [rowFee]
    rw [Nat.add_mul,one_mul]
    omega

def codeFee (b a P d : ℕ) := d*(b*(rowFee b a P+12)+8)

def code (fs : List (Step (E m) S P)) :
    Run (store (m:=m) (enum s nd) fs)
      (codeFee s.size (Fourier.rank (orders m)) P fs.length) :=
  rows fs (fun f => tab (compress (m:=m) ∘ changeSlots (enum s nd) f))
    (fun f => fill _ (line (m:=m) s nd f))

end ThinMatmul.BudgetTransfer.Flat.Tabulate
