import ChainStageColumns
import ColumnXProgram

/-! Simultaneous implementation of the actual Fourier grids, with the
same budget on all three legs. A spectator address is bundled with a
quotient coordinate and a tag on the graded matrix leg. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw)
open PackedRestriction (Slot Dimensions Wire wires)
open PackedReserve (Within)
open PackedHistory (Batch)
open PackedFourier (Ticket)
open PackedBranch (Shapes)
open SingleRun (Three columns radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt paddedAt commonBits)
open IntegralAlgebra.ColumnX (grid padded GridAddr)
open IntegralAlgebra.BodyColumns (Grid)
open scoped Classical
noncomputable section
variable {m n D u h Q N H M p : ℕ} {hm : 0 < m}
  {S X J : Type} {xs : List X} {js : List J} {s : Schedule S}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

def columnCost (n D : ℕ) (p : ℕ → ℕ) (l : List Batch) : Limit :=
  ColumnX.due n D p l + ⟨3*columns (radix n) l,0,0⟩

abbrev bundle (u : ℕ) (xs : List X) (js : List J) :=
  Fin u × {x // x ∈ xs} × {j // j ∈ js}

def listFin (xs : List X) (nd : xs.Nodup) : {x // x ∈ xs} ≃ Fin xs.length :=
  (Equiv.ofBijective (fun i => (⟨xs.get i,List.get_mem _ i⟩ : {x // x ∈ xs}))
    ⟨fun _ _ h => nd.get_inj_iff.mp (congrArg Subtype.val h), by
      rintro ⟨x,hx⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨i,rfl⟩⟩).symm

def bundleFin (u : ℕ) (nd : xs.Nodup) (nj : js.Nodup) :
    bundle u xs js ≃ Fin (u * (xs.length * js.length)) :=
  ((Equiv.refl _).prodCongr (((listFin xs nd).prodCongr (listFin js nj)).trans
    finProdFinEquiv)).trans finProdFinEquiv

def bundled {R : Dimensions}
    (dst : BlockAddr (reserved n D*u) xs js R N ↪ S) :
    GridAddr (bundle u xs js) n D R N ↪ S where
  toFun z := dst (finProdFinEquiv (z.2.1,z.1.1),z.1.2.1,z.1.2.2,z.2.2)
  inj' := by
    rintro ⟨⟨i,x,j⟩,y,z⟩ ⟨⟨i',x',j'⟩,y',z'⟩ e
    obtain ⟨eq,h⟩ := Prod.mk.inj (dst.injective e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

theorem matrix_columns (small : m ≤ 2^commonBits n)
    (dst : BlockAddr (h*u) xs js (grid n l) (columns (radix n) l) ↪ S)
    (hr : h = reserved n D) (dx : xs.Nodup) (dj : js.Nodup)
    (enough : padded n D * u * (xs.length * (js.length *
      (wires (grid n l) (columns (radix n) l)).length)) ≤ s.size) (nd : s.entries.Nodup) :
    Columns n D 7 (Initial.width n) (n^29) s true (columnCost n D (paddedAt w) l) dst
      ((BodyColumns.actual b₀ res hl small).left (BodyColumns.room res hl)
        (padded_group res l hl).cap) := by
  subst h
  have fit : u * (xs.length * js.length) * padded n D *
      (wires (grid n l) (columns (radix n) l)).length ≤ s.size := by
    convert enough using 1
    ring
  obtain ⟨g,ok⟩ := ColumnX.program b₀ res hl small (bundleFin u dx dj)
    (bundled dst) (bundled dst) fit nd
  refine ⟨⟨g.fs,g.depth.trans (Nat.le_add_right ..),g.power.trans (Nat.le_add_right ..),g.bits,?_⟩,?_⟩
  · intro h
    obtain ⟨z,hz,bz⟩ := g.grade h
    exact ⟨z,hz,bz.trans (Nat.le_add_right ..)⟩
  intro v i x j data hdata
  obtain ⟨⟨k,t⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ok v (t,x,j) k data hdata

include b₀ in
theorem actual_bits (small : m ≤ 2^commonBits n) : m ≤ 2^(n^29) :=
  small.trans (Nat.pow_le_pow_right (by decide) ((Initial.common_bits b₀.hn).trans
    (Nat.pow_le_pow_right (by have := b₀.hn; omega) (by decide))))

theorem vector_actual {R L U : Dimensions} {side : Fin 3} {cap : Within (columns (radix n) l) U R}
    {f : Slot → Wire U (columns (radix n) l) → K hm} (p : ℕ → ℕ)
    (dst : BlockAddr h xs js R (columns (radix n) l) ↪ S)
    (z : Grid hm (BodyColumns.width D) (n^29) (columns (radix n) l) (SingleRun.left n l) L U R
      cap side f) (width : BodyColumns.width D ≤ Q) :
    Columns n D 7 Q (n^29) s false (columnCost n D p l) dst z :=
  vector_columns dst z width (Nat.le_add_left ..)
    ((Nat.le_add_left _ _).trans (Nat.le_add_right ..))

end
end ThinMatmul.ChainRows
