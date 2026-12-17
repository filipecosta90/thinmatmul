import StraightEvents

/-! Computable witnesses for Lemma A.2. The obstruction counts and
thresholds are those used in the finite union bounds. -/
namespace ThinMatmul.Sampler.Greedy
open ScanCost PacketExpansion
set_option exponentiation.threshold 2500
set_option maxRecDepth 4096

def outgoing (u : Nat) : Fin (2*u) → List (Fin u) :=
  select (List.finRange (2*u)) (List.finRange u) 16 (fun r i => decide (i ∈ r))
    (levels u ((2*u)/384))

theorem outgoing_correct (u : Nat) (pu : 0 < u) :
    let g := outgoing u
    (∀ i, (g i).length = 16) ∧
      ∀ s : List (Fin (2*u)), s.Nodup → 0 < s.length → 384*s.length ≤ 2*u →
      ∀ t : List (Fin u), t.Nodup → t.length = 10*s.length →
        ¬ ∀ i ∈ s, ∀ j ∈ g i, j ∈ t := by
  let n := (2*u)/384
  have full : 0 < (graph_space u).length := by
    rw [graph_space, instances_length, List.length_finRange]
    exact Nat.pow_pos pu
  have mass := graph_levels (by unfold n; omega : 384*n ≤ 2*u)
  have strict : graph_mass u (levels u n) < (graph_space u).length := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^n)
    omega
  obtain ⟨hg,good⟩ := avoid_all (List.nodup_finRange _) (fun r i => decide (i ∈ r))
    (D:=16) (a:=List.finRange u) (E:=levels u n) strict
  refine ⟨fun i => hg i (List.mem_finRange _),?_⟩
  intro s ns pos small t nt ts all
  obtain ⟨a,ha,pa⟩ := canon (List.nodup_finRange (2*u)) ns (fun i _ => List.mem_finRange i)
  obtain ⟨b,hb,pb⟩ := canon (List.nodup_finRange u) nt (fun i _ => List.mem_finRange i)
  obtain ⟨sa,al⟩ := sets_spec.mp ha
  obtain ⟨sb,bl⟩ := sets_spec.mp hb
  have lev : (a,b) ∈ level u s.length :=
    mem_rectangles.mpr ⟨sa,al,sb,bl.trans ts⟩
  apply good (a,b) (level_subset pos (by unfold n; omega) lev)
  intro i hi j hj
  exact decide_eq_true (pb.mem_iff.mpr (all i (pa.mem_iff.mp hi) j hj))


def graph (u : Nat) : Fin u → List (Fin (2*u)) := incoming (outgoing u)

theorem graph_correct (u : Nat) :
    let G := graph u
    Regular G (List.finRange u) ∧
      Expands G (List.finRange u) := by
  by_cases zero : u = 0
  · subst u
    refine ⟨?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro s ns pos small; omega
  let g := outgoing u
  obtain ⟨hg,expand⟩ := outgoing_correct u (Nat.pos_of_ne_zero zero)
  refine ⟨regular g hg, ?_⟩
  intro s ns pos small
  apply Nat.lt_of_not_ge
  intro low
  rw [List.countP_eq_length_filter] at low
  obtain ⟨t,nt,len,sub⟩ := pad _ (List.filter_sublist.nodup (List.nodup_finRange u))
    low (by omega)
  apply expand s ns pos small t nt len
  intro i hi j hj
  exact sub (List.mem_filter.mpr ⟨List.mem_finRange j, neighborhood g hi hj⟩)


theorem graph_layer (u : Nat) : PacketPeeling.Layer (graph u) (List.finRange u) (2*u) :=
  layer (graph u) _ (graph_correct u).1 (graph_correct u).2

def packet (w d k D : Nat) : Nat → List (Fin (4*w)) :=
  array (List.range d) (List.finRange (4*w)) D k (cutoff w 384) (fun r i => decide (i ∉ r))

theorem packet_correct {w d k D b : Nat} (hw : 0 < w) (space : d+4*w ≤ 2*b)
    (hk : 0 < k) (hk' : k ≤ d) (ample : 2304*b ≤ D*k) :
    let sample := packet w d k D
    (∀ p < d, (sample p).length = D) ∧
      Hits sample d k := by
  let m := 4*w - cutoff w 384
  have hi : w ≤ cutoff w 384 * 384 :=
    (cutoff_le_iff (by decide : 0 < 384)).mp (Nat.le_refl _)
  have lo : cutoff w 384 ≤ w :=
    (cutoff_le_iff (by decide : 0 < 384)).mpr (by omega)
  have pm : 0 < m := by unfold m; omega
  have gap : 4*m^2304 < (4*w)^2304 := by
    have id : m + cutoff w 384 = 4*w := by unfold m; omega
    rw [← id]
    exact draw_gap pm (by omega)
  have hd : 0 < d := Nat.lt_of_lt_of_le hk hk'
  have pos : 0 < b := by omega
  have budget := draw_budget gap (by unfold m; omega) pm pos ample
  let l := List.range d
  let a := List.finRange (4*w)
  have lsize : l.length = d := List.length_range
  have asize : a.length = 4*w := List.length_finRange
  have nb : (sets l k).length * (sets a (cutoff w 384)).length ≤ 4^b := by
    refine Nat.le_trans (Nat.mul_le_mul List.filter_sublist.length_le
        List.filter_sublist.length_le) ?_
    rw [subsets_length, subsets_length, lsize, asize, ← Nat.pow_add]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) space
    rw [Nat.pow_mul] at h
    exact h
  have bound : (sets l k).length * (sets a (cutoff w 384)).length *
      (m^(D*k) * a.length^(D*(l.length-k))) < a.length^(D*l.length) := by
    rw [lsize, asize, ← Nat.mul_assoc]
    have p : 0 < 4*w := by omega
    have h := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ nb) budget)
      (Nat.pow_pos (n := D*(d-k)) p)
    rwa [← Nat.pow_add, ← Nat.left_distrib, Nat.add_sub_of_le hk'] at h
  let test := fun (r : List (Fin (4*w))) i => decide (i ∉ r)
  have cnt : ∀ r, r.Sublist a → r.length = cutoff w 384 → a.countP (test r) = m := by
    intro r hr ht
    have nd : a.Nodup := List.nodup_finRange _
    rw [show test r = fun x => decide (x ∉ r) from rfl,
        miss_count nd (hr.nodup nd) hr.subset, ht, asize]
  have perm : ∀ r s, r.Perm s → ∀ i, test r i = test s i := by
    intro r s h i
    simp [test, h.mem_iff]
  obtain ⟨flen,hf⟩ := avoids_rectangle D k _ m List.nodup_range
      (List.nodup_finRange _) test cnt perm bound
  refine ⟨fun i hi => flen i (List.mem_range.mpr hi), ?_⟩
  intro ps np sp kp ts nt kt
  apply Classical.byContradiction
  intro miss
  apply hf ps np sp kp ts nt (fun i _ => List.mem_finRange i) kt
  intro p hp i hi
  exact decide_eq_true fun hit => miss ⟨p,hp,i,hit,hi⟩


theorem packet_hits {w d k D : Nat} (hw : 0 < w) (fit : 4*w ≤ d)
    (hk : 0 < k) (hk' : k ≤ d) (ample : 2304*d ≤ D*k) :
    (∀ p < d, (packet w d k D p).length = D) ∧ Hits (packet w d k D) d k :=
  packet_correct (b:=d) hw (by omega) hk hk' ample

end ThinMatmul.Sampler.Greedy
