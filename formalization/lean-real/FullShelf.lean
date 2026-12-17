import FullCatalog

/-! The truncation of a single catalog agrees with the compact
records produced at each size. Only the latter are evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7600
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open Cascade.Compile Cascade.Compile.Guarded RunLoans
variable {n d L t N : ℕ}

def Input.tight (u : Input n t L N) : Input n t L N where
  ready := u.ready
  large := u.large
  get j a i := ⟨(u.get j a i).val.compact,Data.compact_valid _ (u.get j a i).property⟩

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)

def item (D : DepthIndex n) (i : choices n) :=
  let hd := D.property
  let hu := Nat.le_of_lt_succ D.val.isLt
  let g := h.job j.val j.property _ hd hu
  emit hl hd hu g i (generated hl hd hu g i (jobs hl hd hu g i))

theorem represents (D : DepthIndex n) :
    ∃ c : CatalogRow n D.val.val (scaleCost L) L (Grid.point n j.val),
      page c = (metadata h.large D.val.val L j.val).fill
        (fun i => (h.item hl j D i).val.compact) :=
  Header.corresponds ((h.ready hl).choose_spec.2.2 j.val j.property _ D.property
    (Nat.le_of_lt_succ D.val.isLt)).1 (fun i => (h.item hl j D i).val)
      (fun i => underlying hl D.property (Nat.le_of_lt_succ D.val.isLt)
        (h.job j.val j.property _ D.property (Nat.le_of_lt_succ D.val.isLt)) i _)

noncomputable def catalog : Catalog n (scaleCost L) L (Grid.point n j.val) :=
  let ok := (h.archive hl 0).label j
  ⟨h.large,h.time,ok.reserve,ok.lo,ok.hi,fun D => (h.represents hl j D).choose⟩

noncomputable def point : Station n (scaleCost L) L := ⟨_,h.catalog hl j⟩

theorem tight_eq (N : ℕ) :
    Guarded.store N (h.point hl j) = (h.archive hl N).tight.shelf j := by
  apply Subtype.ext
  change truncate (h.catalog hl j) N = (h.archive hl N).tight.table j
  unfold truncate Input.table
  congr 2
  funext a
  exact (h.represents hl j (depthIndex a)).choose_spec

noncomputable def list := (aspectList n t).map (h.point hl)

theorem list_size : (h.list hl).length ≤ n+1 := by
  rw [list,List.length_map]
  exact aspect_num n t

theorem shelves (N : ℕ) :
    (h.list hl).map (Guarded.store N) = (h.archive hl N).tight.strips := by
  simp only [list,Input.strips,List.map_map,Function.comp_def,h.tight_eq]

end Paid
end ThinMatmul.BudgetTransfer.Flat
