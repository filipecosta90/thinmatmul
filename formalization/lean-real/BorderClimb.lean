import BorderAlign
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh
variable {r a b c : ℕ} {l u : List ℝ}
inductive Climb (r : ℕ) : List ℝ → ℕ → ℕ → Prop
  | nil (n : ℕ) : Climb r [] n n
  | push {l : List ℝ} {b p h : ℕ}
      (lo : 2 ≤ p) (hi : p+1 ≤ 2*r) (tail : Climb r l (p*h) b) :
      Climb r ((1/((p:ℝ)+1))::l) ((p+1)*h) b

namespace Climb
theorem append (h : Climb r l a b) (g : Climb r u b c) : Climb r (l++u) a c := by
  induction h with
  | nil => exact g
  | push lo hi _ ih => exact .push lo hi (ih g)

theorem partials (hr : 2 ≤ r) (d : ℕ) {j : ℕ} (hj : j ≤ r) :
    Climb r ((List.range j).map (rate r)) (2*r*d) ((2*r-j)*d) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.map_singleton]
    refine (ih (by omega)).append ?_
    let p := 2*r-(j+1)
    have m : 2*r-j = p+1 := by omega
    have rate_eq : rate r j = 1/((p:ℝ)+1) := by rw [rate,m,Nat.cast_add,Nat.cast_one]
    rw [m,rate_eq]
    exact .push (by omega) (by omega) (.nil _)

theorem dyadic (hr : 2 ≤ r) (n d : ℕ) :
    Climb r (rates r n) (r*2^n*d) (r*d) := by
  induction n with
  | zero => simpa [rates] using (Climb.nil (r:=r) (r*d))
  | succ n ih =>
    have l := partials hr (2^n*d) le_rfl
    rw [show 2*r-r = r by omega,← mul_assoc r,
      show 2*r*(2^n*d)=r*2^(n+1)*d by ring] at l
    rw [Dyad.step]
    exact l.append ih

structure Plays (r : ℕ) (l : Script) (u : Box) (a : Track l.length) : Prop where
  sync : ∀ i, Sync r ((a.run i).policy ℚ) i l
  output : ∀ i (w : List Bool), w.length = l.length → a.out i w = Refresh.output i l w
  bound : ∀ k < l.length, a.p k ≤ 2*r
  last : a.v l.length = u

theorem plan (hr : 2 ≤ r) (c : Climb r l a b) (ys : List (Fin 3))
    (len : ys.length = l.length) (v : Box) (pos : ∀ i, 0 < v i) (endp : dim v = b) :
    ∃ t : Track (l.zip ys).length, Plays r (l.zip ys) v t ∧ dim (t.v 0) = a := by
  induction c generalizing ys with
  | nil n =>
    have e : ys = [] := List.length_eq_zero_iff.mp len
    subst ys
    refine ⟨Track.blank v pos,⟨fun _ => trivial,?_,?_,rfl⟩,endp⟩
    · intro i w hw; simp at hw;subst w;rfl
    · simp
  | @push l n p h lo hi tail ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨t,g,eq⟩ := ih ys (Nat.succ.inj len) endp
      let d : t.Push := ⟨y,1/((p:ℝ)+1),p,h,
        ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩,lo,eq.symm⟩
      refine ⟨t.load d,⟨?_,?_,?_,g.last⟩,?_⟩
      · intro i
        change Sync r (((t.load d).run i).policy ℚ) i ((1/((p:ℝ)+1),y)::(l.zip ys))
        rw [Sync]
        refine ⟨observed hr i y _ rfl rfl rfl (by simp [d,Track.run,Track.load]) hi,?_⟩
        intro b
        rw [t.child]
        have f : (if observes i y b then d.y else i) = (if b then y else i) := by
          by_cases e : i=y <;> simp [e,observes,d]
        rw [f]
        exact g.sync _
      · intro i w len
        cases w with
        | nil => simp at len
        | cons b w => exact g.output (if b then y else i) w (Nat.succ.inj len)
      · intro k hk
        cases k with
        | zero => exact Nat.le_of_succ_le hi
        | succ k => exact g.bound k (Nat.lt_of_succ_lt_succ hk)
      · change dim (bump (t.v 0) y h) = _
        rw [dim_bump (t.pos 0 (by omega)),eq,Nat.add_mul,one_mul]

end Climb
end ThinMatmul.Border.Dyad
