import ChainRoutePlan
import LiveOpening

/-! The inventory of one physical dot as an entire function on the
roots. It has exactly the widths of the active clock after a split. -/
namespace ThinMatmul.LiveCap.Inventory
open ReaderPolicy.Shared PackedHistory
open PackedBranch (Job Layout)
open PackedBranch.Parallel (Method Split)
open IntegralAlgebra (K)
noncomputable section
variable {m n s : ℕ} {hm : 0 < m} {bs : List Batch} {j : Job}

theorem active_mem (A : Layout s j) (i : Fin j.batch.s) :
    (A.position i).val ∈ A.active.roots.map Fin.val :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩

theorem passive_out (A : Layout s j) (i : Fin A.t) :
    (A.split.pos (.inr i)).val ∉ A.active.roots.map Fin.val := by
  intro e
  obtain ⟨x,h,e⟩ := List.mem_map.mp e
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  have h := congrArg A.split.read (Fin.ext e)
  rw [Layout.position,A.split.at_pos,A.split.at_pos] at h
  contradiction

theorem marked (A : Layout s j) (h : Rank j.batch) (i : Fin j.batch.s) :
    decide ((A.position i).val ∈ (A.active.exchange h).map Fin.val) = Split.bits A.active h i := by
  have e : (A.position i).val ∈ (A.active.exchange h).map Fin.val ↔ A.position i ∈ A.active.exchange h := by
    constructor
    · intro hx
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hx
      exact Fin.ext eq ▸ hx
    · intro hx; exact List.mem_map.mpr ⟨_,hx,rfl⟩
  simp only [Split.bits,Active.labels,A.root_eq]
  by_cases h : A.position i ∈ A.active.exchange h
  · simp [e,h]
  · simp [e,h]

theorem update_eq (A : Layout s j) (u : Method (K hm) j) (h : Rank j.batch)
    (v : Fin s → ℕ) (z : Bool) :
    (fun i : Fin s => update 0 i.val z (u.second,u.n) j.batch
        (A.active.roots.map Fin.val) ((A.active.exchange h).map Fin.val) (v i)) =
      if 0 ≠ j.batch.held ∧ z = axis j.batch then exitWidths A u v h else v := by
  funext x
  have e := A.split.at_read x
  cases u' : A.split.read x with
  | inl i =>
    have q : A.position i = x := by rw [u'] at e; exact e
    subst x
    by_cases b : 0 ≠ j.batch.held ∧ z = axis j.batch
    · rw [ite_eq_left b,active_eq,update,ite_eq_left ⟨⟨b.1,active_mem A i⟩,b.2⟩,marked]
      rfl
    rw [ite_eq_right b,update,ite_eq_right (fun k => b ⟨k.1.1,k.2⟩)]
  | inr i =>
    rw [u'] at e
    subst x
    rw [update,ite_eq_right (fun k => passive_out A i k.1.2)]
    split
    · exact (passive_eq A u v h i).symm
    · rfl

def profile (n s : ℕ) (P : Policy ℕ bs) (d : Parameters) (v : History bs)
    (t : ℕ) (z : Bool) : Fin s → ℕ :=
  fun i => ReaderPolicy.Shared.follow 0 i.val z d P ((ranks v).take t) 0 (n^92)

theorem after_eq (n : ℕ) (A : Layout s j) (u : Method (K hm) j) (h : Rank j.batch)
    (P : Policy ℕ bs) (d : Parameters) (v : History bs) (t : ℕ) (z : Bool)
    (f : ReaderPolicy.Frame ℕ)
    (hit : ReaderPolicy.ideal P v [] t = some f)
    (batch : f.batch = j.batch)
    (roots : f.roots = A.active.roots.map Fin.val)
    (rank : (execute P v)[t]?.getD [] = (A.active.exchange h).map Fin.val)
    (digits : d t = (u.second,u.n)) :
    profile n s P d v (t+1) z =
      if 0 ≠ j.batch.held ∧ z = axis j.batch then exitWidths A u (profile n s P d v t z) h
      else profile n s P d v t z := by
  rw [← update_eq]
  funext i
  unfold profile
  rw [follow_succ _ _ _ _ _ _ _ _ _ hit,Nat.zero_add,digits,batch,roots,rank]

end
end ThinMatmul.LiveCap.Inventory
