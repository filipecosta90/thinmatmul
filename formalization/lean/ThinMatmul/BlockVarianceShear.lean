import ThinMatmul.BlockVariancePadding
import ThinMatmul.LayerTensor

/-!
# Split digits and shear grades on one padded array

Use the actual slots of the tensor shear on the active factors.
One extra copy value per active factor is present throughout the
shear. Unassigned reserve digits retain their original size. A
cartesian product with the split tuples leaves both laws intact.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std GradedMoments
open ThinMatmul.SpareCopies (Factor cells addresses)
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [CommRing K] {S I : Type}
  {P h d n τ l k σ : Nat}

def reserves (h : Nat) : (m : Nat) → Schedule (addresses h m)
  | 0 => (⟨[()],by simp⟩ : Schedule Unit)
  | m+1 => (Schedule.fin h).pair (reserves h m)

theorem reserves_size (h m : Nat) : (reserves h m).size = h^m := by
  induction m with
  | zero => exact (Nat.pow_zero _).symm
  | succ m ih =>
    change ((Schedule.fin h).pair (reserves h m)).size = _
    rw [Schedule.size_pair,Schedule.size_fin,ih,Nat.pow_succ,Nat.mul_comm]

theorem reserves_nd (h m : Nat) : (reserves h m).entries.Nodup := by
  induction m with
  | zero => exact (show ([()] : List Unit).Nodup by simp)
  | succ m ih => exact Dense.distinct_pair _ _ (List.nodup_finRange _) ih

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem reindex {z : S → A} {γ : A} {l : List S}
    (law : Distributed z γ l) (f : S → I) (g : I → A) (eq : ∀ s, g (f s) = z s) :
    Distributed g γ (l.map f) := by
  induction law with
  | zero rows zero =>
    apply Distributed.zero
    intro i hi
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
    rw [eq,zero _ hs]
  | array rows ds a lo hi small h =>
    apply Distributed.array _ ds a lo hi small
    rw [List.map_map,show g ∘ f = z from funext eq]
    exact h
  | append _ _ ih jh => rw [List.map_append]; exact .append ih jh
  | perm _ h ih => exact .perm ih (h.map f)

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem repeat_law {z : I → A} {γ : A} (l : List S) {p : List I}
    (law : Distributed z γ p) :
    Distributed (fun i : S × I => z i.2) γ (rows l p) := by
  induction l with
  | nil => exact .zero [] (by simp)
  | cons s l ih =>
    exact .append (reindex law (Prod.mk s) _ (fun _ => rfl)) ih

variable (bias : Layer.Bias A) (h p : Nat) (r : K) (dir : Bool) (f : List (Factor K))
  (fit : Layer.Support f P)

def shearRows : Schedule (cells (h+1) f) :=
  ⟨(Layer.shear bias h p r dir f fit).rows,(Layer.shear bias h p r dir f fit).covers⟩

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem shear_nd (nd : ∀ a ∈ f, a.rows.entries.Nodup) :
    (shearRows bias h p r dir f fit).entries.Nodup := by
  induction f with
  | nil => exact (show ([()] : List Unit).Nodup by simp)
  | cons a f ih =>
    have hd := Dense.distinct_pair (Schedule.fin (h+1)) a.rows
      (List.nodup_finRange _) (nd a List.mem_cons_self)
    have eq := Dense.distinct_pair ((Schedule.fin (h+1)).pair a.rows)
      (shearRows bias h p r dir f fit.tail) hd
      (ih fit.tail (fun b hb => nd _ (List.mem_cons_of_mem _ hb)))
    cases dir <;> exact eq

theorem space (h : Nat) (f : List (Factor K)) :
    Layer.space h f = (h+1)^f.length * (f.map (fun a => a.rows.size)).prod := by
  induction f with
  | nil => simp [Layer.space]
  | cons a f ih =>
    rw [Layer.space,List.length_cons,Nat.pow_succ,List.map_cons,List.prod_cons,ih]
    ac_rfl

abbrev Location (moves : List Move) (h D : Nat) (f : List (Factor K)) :=
  Tuple moves × cells (h+1) f × addresses h (D-f.length)

def positions (moves : List Move) (D : Nat) : Schedule (Location moves h D f) :=
  (tuples moves).pair ((shearRows bias h p r dir f fit).pair (reserves h (D-f.length)))

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem positions_nd (moves : List Move) (D : Nat) (nd : ∀ a ∈ f, a.rows.entries.Nodup) :
    (positions bias h p r dir f fit moves D).entries.Nodup :=
  Dense.distinct_pair _ _ (tuples_nd _)
    (Dense.distinct_pair _ _ (shear_nd _ _ _ _ _ _ _ nd) (reserves_nd _ _))

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem positions_size (moves : List Move) (D : Nat) :
    (positions bias h p r dir f fit moves D).size =
      (tuples moves).size * ((h+1)^f.length * (f.map (fun a => a.rows.size)).prod * h^(D-f.length)) := by
  have z : (shearRows bias h p r dir f fit).size = Layer.space h f :=
    Layer.shear_space _ _ _ _ _ _ _
  rw [positions,Schedule.size_pair,Schedule.size_pair,z,reserves_size,space]

/-- The split grade still has the original product law at each padded
array. No split digit is conditioned on whether the split was used. -/
theorem block (hn : 0 < n) (hk : 0 < k) (d l : Nat)
    (bands : List Nat) (short : bands.length ≤ k^2) (D : Nat) :
    let moves := blockMoves d l bands
    Distributed (fun i : Location moves h D f => scale A n (2*k) * center A moves i.1)
      (gap A n d) (positions bias h p r dir f fit moves D).entries :=
  passive hn (by omega : 0 < 2*k) _ _ _ (uniform A _) (block_bound d l bands short)
    ((shearRows bias h p r dir f fit).pair (reserves h (D-f.length))).entries

theorem shear_var (small : f.length ≤ d*τ^2) :
    variance ((Layer.shear bias h p r dir f fit).digits.map Digit.bit) ≤ (d:A)*(τ:A)^2 := by
  apply Std.le_trans (variance_range _).2
  rw [List.length_map,Layer.shear_bits,← Semiring.natCast_pow,← Semiring.natCast_mul]
  exact OrderedRing.natCast_le_natCast_of_le _ _ small

/-- The shear grade, on the same rows as the split grade, uses only
one bit for each actual shear factor. -/
theorem shear (hn : 0 < n) (ht : 0 < τ) (moves : List Move) (D : Nat)
    (small : f.length ≤ d*τ^2) :
    Distributed (fun i : Location moves h D f =>
      scale A n τ * (Layer.shear bias h p r dir f fit).grade i.2.1)
      (gap A n d) (positions bias h p r dir f fit moves D).entries :=
  repeat_law (tuples moves).entries
    (passive hn ht _ _ _ (Layer.shear bias h p r dir f fit).law
      (shear_var bias h p r dir f fit small) (reserves h (D-f.length)).entries)

end ThinMatmul.BlockVariance
