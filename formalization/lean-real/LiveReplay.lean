import LiveSelect

namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Pooled returned Pools)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
variable {m n d s H : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}
    {rs : List Stamp} {ws : List (List Stamp)} {k : ℕ} {es : List Stamp}

private theorem success_transport (hm : 0 < m) (hn : 513 ≤ n)
    (few : s ≤ 2*n^5) (q : Plan s jobs F G) (x : Board s n ws.length es V)
    (stable : ClockPlan.Stable q) (ordered : List.Forall₂ (Fits (cfg n z)) es jobs)
    (eq : es = rs ++ ws.flatten)
    (count : jobs.length ≤ n^20) (small : ∀ j ∈ jobs, j.p+1 ≤ n^2)
    (cash : Fund n s jobs V W) (safe : Safe q x rs ws) :
    ∃ g, attempt hm hn (cfg n z) W (jobs.length + ws.length + 1) rs ws q (eq ▸ x) =
      some g ∧ Mapped (cfg n z) rs ws x g.val := by
  subst es
  have hit := success hm hn few _ q x (Nat.lt_succ_self _) stable ordered count small cash safe
  exact ⟨_,Option.some_get hit |>.symm,((attempt hm hn (cfg n z) W _
    rs ws q x).get hit).property.2⟩

theorem replay (hm : 0 < m) (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (hk : windows n u.chunk = k+1) (cuts : sheets n u.chunk = rs::ws) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      Routed.Ready n f ∧ Mapped (cfg n z) rs ws (start u hk) f ∧
      ∀ {x : Pools} (pos : 0 < n^50) (ok : Pooled jobs (n^50) V x),
        select hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩ := by
  have count : jobs.length ≤ n^20 := le_trans (Nat.le_succ _) (u.few_plus mark)
  have flat := sheets_flat n u.chunk
  have size := sheets_length n u.chunk
  rw [cuts,List.flatten_cons] at flat
  rw [cuts,List.length_cons,hk] at size
  have same : k = ws.length := by omega
  subst k
  have hn := u.hn
  have safe : Safe q (start u hk) rs ws := by
    refine ⟨fun _ _ => floor_start hn count,?_⟩
    intro i p v
    have f := sheets_start hn mark v p i
    rw [cuts] at f
    exact f
  obtain ⟨g,go,cert⟩ := success_transport hm hn
    (u.narrow.trans (Nat.mul_le_mul_left 2 u.hd)) q (start u hk)
    mark.stable mark.ordered flat.symm count (mark.size (by change 257 ≤ n;omega))
    (u.kept_fund mark) safe
  refine ⟨g.val,g.property.1,cert,?_⟩
  intro x pos ok
  simp only [select,dite_eq_left u.hs,interval_eq u mark,readCrop_eq]
  unfold attemptCrop
  split
  · rename_i h; rw [cuts] at h; contradiction
  · rename_i h
    rw [cuts] at h
    cases h
    unfold tryCut
    erw [go]
    rfl

end ThinMatmul.LiveCap.Inventory
