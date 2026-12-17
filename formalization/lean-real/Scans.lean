import RealMarked
import ThinMatmulReal
import ThinMatmul.WeightedScanTranspose

/-! Lemma A.1 with ordinary real scores. The coefficient ring may
be chosen independently of the real numbers used for counting. -/
namespace ThinMatmul.WeightedScan
open ThinMatmul.WeightedRows
open ThinMatmul.ScanCircuit (matrix coeff sumOn)
open ThinMatmul.RealScores
open ThinMatmul.Transpose (Network)
universe u
variable {I J : Type} {K : Type u} [CommRing K] [DecidableEq I] [DecidableEq J]
variable {γ R : ℝ} {d L : ℕ}

theorem real_scores (N : Network K J I) (s : I → ℝ)
    (pos : 0 < γ) (le : γ ≤ R) (cap : ∀ i, s i ≤ R)
    (hm : (N.outputs.entries.map (Real.exp ∘ s)).sum ≤ (N.inputs.size:ℝ)/2)
    (hd : 0 < d) (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) :
    ((requested s N.outputs.entries γ d).length : ℝ) ≤
      ((N.outputs.entries.map (Real.exp ∘ s)).sum * Real.exp (-γ))^d ∧
    singleCost N s d ≤ 2*d*N.inputs.size^d*L ∧
    (∀ (X : List J → K) (row : List I), row.length = d → (d:ℝ)*γ ≤ value s row →
      single N s d X row =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X t)) ∧
    ∃ code : Code K γ R d, ∀ B ≥ d,
      (allCost N s code B : ℝ) ≤ ((100*16*2305*B*N.inputs.size^d*L : ℕ):ℝ)*R/γ ∧
      (reverseAllCost N s code B : ℝ) ≤ ((401*16*2305*B*N.inputs.size^d*L : ℕ):ℝ)*R/γ ∧
      (∀ (X : Fin B → List J → K) (i : Fin B) (row : List I), row.length = d →
        (d:ℝ)*γ ≤ value s row → allBatches N s code X i row =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X i t)) ∧
      ∀ (Y : Fin B → List I → K) (i : Fin B) (t : List J), t ∈ words N.inputs.entries d →
        reverseAll N s code Y i t = sumOn (requested s N.outputs.entries γ d)
          (fun row => coeff (matrix N) row t * Y i row) := by
  have h : mass s exponential N.outputs.entries * 2 ≤ (N.inputs.size:ℝ) :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hm
  obtain ⟨n,price,ok,_⟩ := lemma_B1 N s exponential pos le cap h hd hL hc
  obtain ⟨_,code,run⟩ := shared_both N s exponential pos le cap h hd hL hc
  refine ⟨n,price,ok,code,?_⟩
  intro B large
  obtain ⟨f,r,u,v⟩ := run B large
  exact ⟨(le_div_iff₀ pos).mpr f,(le_div_iff₀ pos).mpr r,u,v⟩

end ThinMatmul.WeightedScan

namespace ThinMatmul.MarkedRows
open ThinMatmul.Transpose (Network)
open ThinMatmul.WeightedRows (words)
open ThinMatmul.ScanCircuit (cost run reverseCost reverse coeff matrix sumOn)
universe u
variable {I J : Type} {K : Type u} [CommRing K] [DecidableEq I] [DecidableEq J]
variable {η : ℝ} {d L : ℕ}

/-- The earlier marked-row lemma. One and many arrays use exactly the same real cutoff,
including equality. Each transpose uses each requested row once. -/
theorem single_and_shared (N : Network K J I) (mark : I → Bool)
    (hd : 0 < d) (hη : 0 < η) (one : η ≤ 1)
    (hm : N.outputs.entries.countP (fun i => !mark i) = N.inputs.size)
    (small : (N.outputs.entries.countP mark:ℝ) ≤ (4:ℝ)^(-2/η) * N.inputs.size)
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size*L) :
    let a := ⌈η*d⌉₊
    let rows := (words N.outputs.entries d).filter
      (fun row => decide (η*d ≤ (row.countP mark:ℝ)))
    (rows.length:ℝ) ≤ ((N.inputs.size:ℝ)/8)^d ∧
    cost N mark a d d ≤ 2*d*N.inputs.size^d*L ∧
    reverseCost N mark a d d ≤ 5*d*N.inputs.size^d*L ∧
    (∀ (x : List J → K) (w : List I), w ∈ words N.outputs.entries d →
      η*d ≤ (w.countP mark:ℝ) →
      run N mark a d d x w =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) w t * x t)) ∧
    (∀ (y : List I → K) (t : List J), t ∈ words N.inputs.entries d →
      reverse N mark a d d y t = sumOn rows (fun w => coeff (matrix N) w t * y w)) ∧
    ∃ C : Code K a d d, ∀ B ≥ d, RealShared N mark (η := η) C B L := by
  obtain ⟨ha,_,gap⟩ := parameters hd hη one small
  obtain ⟨price,fwd⟩ := ScanCircuit.forward_matrix N mark _ d d L base ha hd hm gap
  obtain ⟨costRev,back⟩ := ScanCircuit.backward N mark _ d d L hL base ha hd hm gap
  obtain ⟨C,ok⟩ := marked_rows_real N mark hd hη one hm small hL base
  refine ⟨(ok d le_rfl).1,?_,costRev,?_,?_,C,ok⟩
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using price
  · exact fun x w mem hit => fwd x w mem ((cutoff_real hd η).mpr hit)
  · simpa only [cutoff_real hd η] using back

end ThinMatmul.MarkedRows

namespace ThinMatmul.RecursivePacket
open ThinMatmul.PacketRecovery
universe u

/-- Lemma A.2 with a packet size independent of the depth.
The same integer encoder and recovery plans work for all abelian groups. -/
theorem real_packets {χ : ℝ} {d : ℕ} (pos : 0 < χ) (one : χ ≤ 1) (hd : 0 < d) :
    let D := ⌈2304/χ⌉₊
    ∃ (w : ℕ) (c : Code w) (sample : ℕ → List (Fin (4*w)))
      (hs : ∀ p < d, (sample p).length = D),
      0 < w ∧ d ≤ 8*w ∧ w ≤ d ∧ c.additions ≤ 96*w ∧
      ∀ good : ℕ → Bool, ⌈χ*d⌉₊ ≤ (List.range d).countP good →
        ∃ (p : Plan w) (pick : Fin (4*w) → Symbol d D), p.cost ≤ 96*w ∧
          ∀ {A : Type u} [AddCommGroup A] (x : Fin w → A) (v : Symbol d D → A),
            (∀ s, good s.1.val = true → v s = c.encode x (position sample hs s)) →
            p.eval (v ∘ pick) = x := by
  have hk := Nat.ceil_pos.mpr (show 0 < χ*d by positivity)
  have kd : ⌈χ*d⌉₊ ≤ d := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) one)
  have ample : 2304*d ≤ ⌈2304/χ⌉₊ * ⌈χ*d⌉₊ := by
    have h : (2304:ℝ)*d ≤ (⌈2304/χ⌉₊:ℝ) * ⌈χ*d⌉₊ := by
      conv => lhs; rw [← div_mul_cancel₀ (2304:ℝ) pos.ne', mul_assoc]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    exact_mod_cast h
  obtain ⟨w,c,sample,hs,p,q,r,cost,_,_,dec⟩ := packet_code.{u} MarkedRows.graphs hk kd ample
  exact ⟨w,c,sample,hs,p,q,r,cost,fun good hg => by
    obtain ⟨plan,pick,bound,correct⟩ := dec good hg
    exact ⟨plan,pick,bound,fun {_} _ => correct⟩⟩

end ThinMatmul.RecursivePacket
