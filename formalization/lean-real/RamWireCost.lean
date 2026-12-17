import RamWireTable

/-! Uniform field bounds and polynomial charges for constructing the
table and consulting a numbered output. A listing may contain more
clear instructions than it has emitted arithmetic gates. -/
namespace ThinMatmul.WordRAM.Flat.Physical
variable {A B X : Type} {u : Port A} {v : Port B} {b : ℕ} {L : Listing A B}

structure Room (u : Port A) (v : Port B) (L : Listing A B) (b : ℕ) : Prop where
  length : L.size ≤ b
  addresses : L.Bounded b
  labels : u.width+1 ≤ b ∧ v.width+1 ≤ b
  fees : u.price ≤ b ∧ v.price ≤ b

theorem sumBound (l : List X) (f : X → ℕ) (n : ℕ) (h : ∀ x ∈ l, f x ≤ n) :
    (l.map f).sum ≤ l.length*n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (ih fun _ m => h _ (List.mem_cons_of_mem _ m)) (h x List.mem_cons_self)

namespace Room
variable (h : Room u v L b)
include h

theorem exec : (execute u L).Well b (L.inputs.length+L.body.length) :=
  execute_bound _ _ h.addresses h.labels.1 h.length

theorem fit : L.inputs.length+L.body.length ≤ b ∧ L.taps.length ≤ b :=
  ⟨(Nat.le_add_right ..).trans h.length,(Nat.le_add_left ..).trans h.length⟩

theorem small : Small (L.taps.map (tap v)) b := by
  intro c m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  exact ⟨(v.fit _).trans (Nat.le_of_succ_le h.labels.2),
    by simp only [tap,num_size];exact (h.addresses.2.2 p hp).le⟩

theorem memory :
    Small (table u v L).cells b ∧ (table u v L).fallback.length ≤ b ∧
      (table u v L).cells.length ≤ b := by
  refine ⟨(resolve_bound _ h.exec h.small).1,(h.exec.load (key:=[]) (Nat.zero_le _)).1,?_⟩
  change (resolve (execute u L) (L.taps.map (tap v))).1.length ≤ b
  rw [resolve_ok,List.length_map,List.length_map]
  exact h.fit.2

theorem visit_bound : (table u v L).visits ≤ 1536*(b+1)^3 := by
  let p := execute u L
  let n := L.inputs.length+L.body.length
  have a : p.Well b n := h.exec
  have sn : n ≤ b := h.fit.1
  have run := a.used.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sn 2))
  have taps := (resolve_bound _ a h.small).2
  rw [List.length_map] at taps
  have top := taps.trans (Nat.mul_le_mul h.fit.2
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ sn)))
  have bottom := (a.load (key:=[]) (Nat.zero_le _)).2.trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ sn))
  have stack := (sumBound p.stack lineBits (16*(b+1)) (by
    intro g m
    have := a.operands g m
    unfold lineBits;omega)).trans (Nat.mul_le_mul_right _ (a.rows.trans sn))
  change p.cost + (resolve p (L.taps.map (tap v))).2 + (p.read []).2 +
    (p.stack.map lineBits).sum+8 ≤ _
  nlinarith only [run,top,bottom,stack,Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]

theorem line_read :
    ((table u v L).lines.map u.gateRead).sum ≤ b * (16*(b+1)) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (h.exec.rows.trans h.fit.1))
  rw [show (execute u L).stack.length = (table u v L).lines.length from
    (List.length_reverse (as:=(execute u L).stack)).symm]
  apply sumBound
  intro g mem
  have f := h.exec.operands g (List.mem_reverse.mp mem)
  rw [lines_ok] at mem
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
  simp only [Port.line] at f
  have x := u.signal_budget w.2.1
  have y := u.signal_budget w.2.2
  have z := h.fees.1
  simp only [Port.gateRead,Port.line]
  omega

theorem setup_bound : (table u v L).setup u ≤ 2048*(b+1)^3 := by
  apply (Nat.add_le_add h.visit_bound h.line_read).trans
  nlinarith only [Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]

theorem query_bound [DecidableEq B] (x : B) :
    ((table u v L).query u v x).2 ≤ 256*(b+1)^2 := by
  obtain ⟨small,fall,count⟩ := h.memory
  obtain ⟨z,w⟩ := fetch_ok small (v.put x) _ fall
  have a := w.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ count))
  rw [output_ok] at z
  have p := (v.write_le x).trans h.fees.2
  have r := u.signal_budget (L.lower.out x)
  have k := h.fees.1
  simp only [Table.query,output_ok]
  nlinarith only [p,r,k,a,z,Nat.zero_le b,Nat.zero_le (b^2)]

end Room
end ThinMatmul.WordRAM.Flat.Physical
