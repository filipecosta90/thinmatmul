import BorderPairBudget
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real
open scoped Classical


theorem part_good {jobs : Tail.Jobs} {l : List Dyadic.Pair} {a b : ℕ}
    (path : Dyadic.Path l a b) (times : jobs.map Prod.fst = Dyadic.times ℝ l) :
    ∀ d ∈ jobs, 0 < d.1 ∧ 2*d.1≤1 := by
  have good : ∀ p ∈ l, p.Valid := by
    clear times
    induction path with
    | nil => simp
    | cons h _ ih => simp [h];exact ih
  intro d hd
  have mem := List.mem_map_of_mem (f:=Prod.fst) hd
  rw [times,Dyadic.times,List.mem_map] at mem
  obtain ⟨p,inl,hp⟩ := mem
  rw [←hp]
  have e := Dyadic.frac_spec (K:=ℝ) (good p inl)
  exact ⟨e.1,e.2.1⟩

theorem last_mem {jobs : Tail.Jobs} {d : ℝ × Bool} (hd : d ∈ jobs) :
    Tail.last d.2 d.1 ∈ Tail.moves jobs := by
  induction jobs with
  | nil => contradiction
  | cons j jobs ih =>
    obtain ⟨x,b⟩ := j
    rw [Tail.moves,List.mem_append]
    rcases List.mem_cons.mp hd with rfl|mem
    · simp
    · exact .inl (ih mem)

theorem moves_good {jobs : Tail.Jobs} {d : ℝ × Bool}
    (ok : ∀ j ∈ jobs, 0 < j.1 ∧ 2*j.1≤1)
    (h : Tail.last d.2 d.1 ∈ Tail.moves jobs) : 0<d.1 ∧ 2*d.1≤1 := by
  induction jobs with
  | nil => simp [Tail.moves] at h
  | cons j jobs ih =>
    obtain ⟨x,b⟩ := j
    rw [Tail.moves,List.mem_append] at h
    rcases h with small|last
    · exact ih (fun j hj => ok j (by simp [hj])) small
    simp only [List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with eq|eq
    · have p := congrArg Tail.Move.aim eq
      contradiction
    · have p := congrArg (fun m : Tail.Move => m.chance (1/2)) eq
      simp only [Tail.last,Gains.B] at p
      have hx : 0 < x ∧ 2*x ≤ 1 := ok (x,b) (by simp)
      constructor <;> linarith

theorem Groups.good {r a b : ℕ} {g : Chunks} (h : Groups r a b g) :
    ∀ item ∈ g, ∀ d ∈ item.1, 0<d.1 ∧ 2*d.1≤1 := by
  induction h with
  | nil => simp
  | cons path times _ _ _ ih =>
    intro item mem
    rcases List.mem_cons.mp mem with rfl|small
    · exact part_good path times
    exact ih _ small

theorem Setup.jobs_good {n F H B r I q : ℕ} {τ δ : ℝ} {L U : Gains}
    {jobs : Tail.Jobs} {g : Chunks} (s : Setup n F H B r I q τ δ L U jobs g) :
    ∀ d ∈ jobs, 0 < d.1 ∧ 2*d.1≤1 := by
  intro d hd
  have e := last_mem hd
  rw [←s.moves,code,List.mem_flatMap] at e
  obtain ⟨z,hz,h⟩ := e
  exact moves_good (s.groups.good z hz) h
end ThinMatmul.Border.Paired
namespace ThinMatmul.Border.Global
end ThinMatmul.Border.Global
