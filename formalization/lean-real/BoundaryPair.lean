import BoundaryRate

/-! A pair of moves refreshes the first label, credits exactly
one of the two sides, and then refreshes the targeted side. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
variable {l : List Move} {F G : Test}
variable {f x y t b m : ℝ}

open Gains (A B A₀ B₀)
abbrev Jobs := List (ℝ × Bool)

def first (t : ℝ) : Move := ⟨none,A t,fun _ _ => 0⟩

def reward (j : Bool) (t : ℝ) (i z : Mark) : ℝ :=
  let side := decide (z = some (!j))
  match i with
  | none => if side then time t else 0
  | some k => if j = k then (if side then 0 else time t) else (if side then time t else 0)

def last (j : Bool) (t : ℝ) : Move := ⟨some j,B t,reward j t⟩

def moves : Jobs → List Move
  | [] => []
  | (t,j)::l => moves l ++ [first t,last j t]

def per (f : ℝ) := 32*(f-1/2)^2

theorem local_pair (j : Bool) (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Range f) :
    ∀ a ∈ [first t,last j t], Good f a ∧ Change f (1/2) (per f) a := by
  have hp : 0 < f := by linarith [hf.1]
  have hq : f < 1 := by linarith [hf.2]
  obtain ⟨ak,al,bk,bl⟩ := Gains.tilted ht hu hp hq
  obtain ⟨av,au,bv,bu⟩ := Gains.probabilities ht hu
  obtain ⟨⟨ra,_⟩,⟨rb,_⟩⟩ := rates ht hu hf
  obtain ⟨aa,bb⟩ := Gains.tilt_diff ht hu hp hq
  obtain ⟨a₀,b₀⟩ := reference t
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · simp only [Good,Change,first,a₀,per]
    refine ⟨⟨ak,al,fun _ _ => ⟨le_rfl,by positivity⟩⟩,av,au,?_⟩
    exact comparison ht hu av (Gains.base_le ht hu).1 ra
      (c:=1-A t f) (by rw [abs_le];constructor <;> linarith) (by rw [aa];ring)
  · simp only [Good,Change,last,b₀,per]
    refine ⟨⟨bk,bl,?_⟩,bv,bu,?_⟩
    · intro i z
      have lo := ht.trans_le (clock ht hu).1
      have bound : time t ≤ 8*B t f := by linarith [(clock ht hu).2.2]
      cases i <;> simp only [reward] <;> split_ifs <;> constructor <;> linarith
    · exact comparison ht hu bv (Gains.base_le ht hu).2 rb (c:=1)
        (by norm_num) (by rw [bb];ring)

theorem population {s : Jobs} (mesh : Gains.Mesh (s.map Prod.fst)) (hf : Range f) :
    (∀ a ∈ moves s, Good f a ∧ Change f (1/2) (per f) a) ∧
      mass f (moves s) ≤ 2*Gains.duration RealScores.logarithm (s.map Prod.fst) := by
  induction s with
  | nil => simp [moves,mass,Gains.duration]
  | cons a s ih =>
    obtain ⟨t,j⟩ := a
    cases mesh with
    | cons rest ht hu _ _ =>
      obtain ⟨ok,cost⟩ := ih rest
      refine ⟨?_,?_⟩
      · rw [moves,List.forall_mem_append]
        exact ⟨ok,local_pair j ht hu hf⟩
      · have r := rates ht hu hf
        change mass f _ ≤ 2*(time t + Gains.duration RealScores.logarithm (s.map Prod.fst))
        rw [moves]
        have u : mass f (moves s ++ [first t,last j t]) = mass f (moves s)+ (A t f+B t f) := by
          simp [mass,first,last]
        rw [u]
        linarith [r.1.2,r.2.2,(clock ht hu).1]

end
end ThinMatmul.Border.Tail
