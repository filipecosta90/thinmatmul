import ClockChoose
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

namespace Unrank

variable {b : Batch}

theorem seek_eq (l : List I) (k r : ℕ) (h : r < (subsets l k).length) :
    (seek l l.length k r (bin l.length k)).value = (subsets l k)[r] := by
  induction l generalizing k r with
  | nil =>
    cases k with
    | zero =>
      have : r = 0 := by simpa [subsets] using h
      subst r
      simp [subsets,seek]
    | succ => simp [subsets] at h
  | cons i l ih =>
    cases k with
    | zero =>
      have : r = 0 := by simpa [subsets] using h
      subst r
      simp [subsets,seek]
    | succ k =>
      have cap : r < bin l.length k + bin l.length (k+1) := by
        simpa only [subsets_length,List.length_cons,bin] using h
      simp only [seek,List.length_cons,left,Nat.succ_sub_one]
      by_cases q : r < bin l.length k
      · have m : r < ((subsets l k).map (i::·)).length := by
          simpa only [List.length_map,subsets_length]
        have v : r < (subsets l k).length := by simpa only [subsets_length]
        rw [ite_eq_left q]
        simp only [subsets,List.getElem_append_left m,List.getElem_map,ih k r v]
      · have m : ((subsets l k).map (i::·)).length ≤ r := by
          simp only [List.length_map,subsets_length];omega
        have v : r - bin l.length k < (subsets l (k+1)).length := by
          rw [subsets_length]
          omega
        rw [ite_eq_right q]
        simp only [bin,Nat.add_sub_cancel_left,
          subsets,List.getElem_append_right m,List.length_map,subsets_length,ih _ _ v]

theorem seek_cost (l : List I) (k r : ℕ) (h : r < bin l.length k) :
    let p := seek l l.length k r (bin l.length k)
    p.ops ≤ 10*l.length+2 ∧ p.peak ≤ 2^(l.length+l.length) := by
  dsimp only
  induction l generalizing k r with
  | nil => simp [seek]
  | cons i l ih =>
    cases k with
    | zero => simp only [seek];exact ⟨by omega,Nat.two_pow_pos _⟩
    | succ k =>
      have fit : k+1 ≤ l.length+1 := by
        by_contra! bad
        rw [List.length_cons,bin_zero bad] at h
        omega
      have cap : r < bin l.length k + bin l.length (k+1) := by
        simpa only [List.length_cons,bin] using h
      have inc := Nat.pow_le_pow_right (n:=2) (by decide)
        (show l.length+l.length ≤ (l.length+1)+(l.length+1) by omega)
      have now := (Nat.le_succ (l.length+1)).trans (inside _)
      have peak := peak_mul (bin_le (l.length+1) (k+1)) (fit.trans now)
      simp only [seek,List.length_cons,left,Nat.succ_sub_one]
      by_cases q : r < bin l.length k
      · rw [ite_eq_left q]
        obtain ⟨u,v⟩ := ih k r q
        exact ⟨by dsimp;omega,max_le (v.trans inc) (max_le (now.trans (broad _)) peak)⟩
      · rw [ite_eq_right q]
        have e : bin (l.length+1) (k+1) - bin l.length k = bin l.length (k+1) := by
          rw [bin,Nat.add_sub_cancel_left]
        rw [e]
        obtain ⟨u,v⟩ := ih (k+1) (r - bin l.length k) (by omega)
        exact ⟨by dsimp;omega,max_le (v.trans inc) (max_le (now.trans (broad _)) peak)⟩

end Unrank
end ThinMatmul.LiveCap.Computed

namespace ThinMatmul.LiveCap.Computed.Unrank
open PackedHistory
variable {I : Type} {b : Batch}

def decode (a : Active I b) (r : Rank b) : Run (List I) :=
  let p := rise b.s b.k
  let q := seek a.roots b.s b.k r.val p.value
  ⟨q.value,p.ops+q.ops+2,max p.peak q.peak⟩

theorem decode_correct (a : Active I b) (r : Rank b) :
    (decode a r).value = a.exchange r := by
  simpa only [decode,rise_eq,a.size,Active.exchange] using
    seek_eq a.roots b.k r.val (by rw [a.size_eq];exact r.isLt)

theorem decode_cost (a : Active I b) (r : Rank b) :
    (decode a r).ops ≤ 16*b.s+6 ∧ (decode a r).peak ≤ 2^(2*b.s) := by
  obtain ⟨u,v⟩ := rise_cost b.s b.k b.fit
  have test := seek_cost a.roots b.k r.val (by rw [a.size];exact r.isLt)
  simp only [a.size] at test
  simp only [decode,rise_eq,u,max_le_iff,two_mul]
  exact ⟨by have := b.fit; omega, v, test.2⟩

def tariff {X : Type} (p : Run X) := p.ops*(p.peak.log2+1)^2

theorem decode_price (a : Active I b) (r : Rank b) :
    tariff (decode a r) ≤ (16*b.s+6)*(2*b.s+1)^2 := by
  have t := decode_cost a r
  refine Nat.mul_le_mul t.1 (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _)
  by_cases h : (decode a r).peak = 0
  · rw [h]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr
    (t.2.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

end ThinMatmul.LiveCap.Computed.Unrank
