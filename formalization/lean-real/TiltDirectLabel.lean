import TiltDirectCompact

/-! The direct first leg has deeper register types at the leaves than
the sparse vector legs. Each graft writes all the input links, which
already cover a path of length seven per powered coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.WireNames
open Lean.Grind ScanCircuit Transpose GroupedRect PowerDigits
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {A B : Type} {X Y : Nat → Type}
variable (b : Axis B Y) (a : Axis A X) (F : B → A → K)
  (C : Network K A B)
variable {permit : K → Prop} [DecidableEq A] [∀ t, DecidableEq (Y t)]

variable {M d : Nat}
def branch_next (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (up : 2 ≤ M) (h : Labels M 7 C.Reg) (base : Labels M 5 A)
    (out : ∀ i, i ≤ t+1 → Labels M 5 (Y i)) : Labels M (7*(t+1)) (Compute.network_succ b a F C hc ok t).1.Reg := by
  match t with
  | 0 =>
    unfold Compute.network_succ
    dsimp only
    repeat
      first | apply carry | apply back
      · simp
    exact h.extend (by omega)
  | t+1 =>
    let L := repeatNetwork a.base a.distinct (Compute.network_succ b a F C hc ok t).1
    let R := repeatNetwork (b.items (t+1)) (b.nd (t+1)) C
    let Q := (Renaming.swap (Y (t+1)) A).rename (Renaming.swap (Y (t+1)) B) R
    let prev := branch_next hc ok t up h base (fun i he => out i (by omega))
    let u : Labels M 13 Q.Reg := (out (t+1) (by omega)).pair h
    let v : Labels M (5+(7*(t+1))+1) L.Reg := base.pair prev
    exact (v.plus u up).extend (by omega)

def branch_powered (hc : Allowed permit C.gates)
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat)
    (up : 2 ≤ M) (h : Labels M 7 C.Reg) (base : Labels M 5 A)
    (out : ∀ i, i ≤ t → Labels M 5 (Y i)) : Labels M (7*t) (Compute.network_allowed b a F C hc ok t).1.Reg := by
  cases t with
  | zero => exact (.zero M : Labels M 0 Unit).extend (by omega)
  | succ t => exact branch_next b a F C hc ok t up h base out

end ThinMatmul.WireNames

namespace ThinMatmul.WireNames
open Transpose GroupedRect Addressed
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
    {I J L O : Type} {M d : ℕ}

/-- The input links can pay for each component of the appended name. -/
def calls_paid (A : Safe ok I) (up : 2 ≤ M)
    [DecidableEq J] (l : List J) (D : Network K L O) (X : (I → K) → J → L → K)
    (ins : ∀ j ∈ l, ∀ i, A.Has (fun x => X x j i)) (safe : Allowed ok D.gates)
    (start : ready M A) (labels : Labels M d D.Reg)
    (inputs : d ≤ D.inputs.size) (live : 0 < d) :
    ready M (A.calls l D X ins safe).dest := by
  unfold Safe.calls
  apply repeated _ _ _ _ _ start
  intro j hj B ab hb
  let f := fun i => (ab _ (ins j hj i)).val
  change bounded M (Bank.graft B.N D f)
  apply (Labels.plus hb labels up).extend
  unfold Schedule.size at inputs
  simp only [Bank.graft,Link.link,Bank.ports,List.length_append,List.length_map]
  omega

theorem input_links {I x y t : ℕ} (S : Schedule (Combine.Block (I^t) (x^t) (y^t)))
    (hi : 7 ≤ I) (hx : 0 < x) (hy : 0 < y) : 7*t ≤ S.size := by
  have scale : 7*t ≤ I^t := by
    clear S
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have le := Nat.mul_le_mul_left (I^k) hi
      cases k with
      | zero => simp;omega
      | succ k => omega
  let T := Combine.Block (I^t) (x^t) (y^t)
  have e : S.entries.toFinset = Finset.univ := by ext i;simp [S.covers i]
  have more : Fintype.card T ≤ S.size := by
    change Fintype.card T ≤ S.entries.length
    rw [← Finset.card_univ,← e]
    exact List.toFinset_card_le _
  simp only [T,Combine.Block,Fintype.card_prod,Fintype.card_fin] at more
  exact scale.trans ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hx _) (pow_pos hy _))).trans more)

end ThinMatmul.WireNames
