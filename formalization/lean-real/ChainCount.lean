import RunTicket

/-! Each actual ticket uses at most twice the mesh radius divided
by the logarithmic scale many blocks. This includes the short group. -/
namespace ThinMatmul.RunLoans
variable {μ : ℕ} {plain : Bool}
open Population (r ell ell_pos level_ell)
open SingleRun (Three Trace mesh ell_le_r)
open PackedFourier (Ticket)
open PackedBranch (Layouts Job Pools Shapes)
variable {s n d : ℕ} {ts us vs : List Ticket} {t : Ticket}
  {a : Three n d μ} {T : Trace s n μ}

private theorem length_eq {bs : List (List Job)} {ps : List Pools} {F G : Shapes s}
    (h : Layouts s bs ps F G) : bs.length = ps.length := by
  induction h with
  | done => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

private theorem short {bands : List ℕ} (mem : bands ∈ mesh n)
    (h : Aligned T bands t) : t.blocks.length * ell n ≤ 2*r n := by
  have h₁ : bands.length ≤ r n * ell n :=
    PackedPool.group_length (level_ell n).1 (ell_pos n) mem
  obtain ⟨F,G,⟨l⟩⟩ := h.2.2
  rw [length_eq l,PackedBranch.pools,List.length_map,List.length_reverse]
  apply Nat.le_of_mul_le_mul_right _ (ell_pos n)
  rw [Nat.mul_assoc,← sq,Nat.mul_assoc]
  exact (BlockVariance.parts_count (Nat.pow_pos (ell_pos n)) bands).trans
    ((Nat.add_le_add h₁ (show ell n^2 ≤ r n * ell n by rw [sq]; exact Nat.mul_le_mul_right _ (ell_le_r n))).trans_eq
      (by rw [two_mul]))

private theorem follow_mem {bands : List (List ℕ)}
    (h : List.Forall₂ (Aligned T) bands ts) (ht : t ∈ ts) :
    ∃ l ∈ bands, Aligned T l t := by
  induction h with
  | nil => simp at ht
  | cons h _ ih =>
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨l,hl,e⟩ := ih ht
    exact ⟨l,List.mem_cons_of_mem _ hl,e⟩

private theorem from_trace (h : Follows T ts) (ht : t ∈ ts) :
    t.blocks.length * ell n ≤ 2*r n := by
  obtain ⟨l,hl,e⟩ := follow_mem h ht
  exact short (List.mem_reverse.mp hl) e

theorem Tickets.short (h : Tickets a ts us vs) (ht : t ∈ ts ++ us ++ vs) :
    t.blocks.length * ell n ≤ 2*r n := by
  rcases List.mem_append.mp ht with ht|ht
  · exact (List.mem_append.mp ht).elim (from_trace h.a₁) (from_trace h.a₂)
  · exact from_trace h.a₃ ht

end ThinMatmul.RunLoans
