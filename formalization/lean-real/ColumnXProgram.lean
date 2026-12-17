import ColumnXActual
import ChainRows

/-! Transport the column program without extra steps to the register
array used by the packed chain. Every placement is allowed. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open WindowPower (budget)
open PackedFourier.X (join join_onto)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
open Classical
variable {P A L R : Dimensions} {d C c : ℕ} {q : Table (K hm) P d}

open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open SingleRun (Three columns radix calls)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
variable {M H p : ℕ} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

open ChainRows (Limit)
open PackedBranch (batches)

def rounds (n D f : ℕ) := f/(D*ell n^2)+2

def units (n d f t : ℕ) : Limit where
  steps := 6*f+4*t+1
  grade := (8*ell n+2)*t+1
  power := (6*f+2*t)*radius n+d

def due (n D : ℕ) (p : ℕ → ℕ) (l : List Batch) :=
  units n (columns (radix n) l) (count n p l) (rounds n D (count n p l))

def fee (n D : ℕ) (p : ℕ → ℕ) (t : Ticket) : Limit := due n D p (batches t.blocks)

theorem rounds_le (n D f : ℕ) :
    rounds n D f * (D*ell n^2) ≤ f + 2*(D*ell n^2) := by
  rw [rounds,Nat.add_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem Cost.le {g : Program hm n D N} {f t : ℕ}
    (h : Cost g d f t) (pos : 0 < D) :
    let u := units n d f (rounds n D f)
    g.fs.length ≤ u.steps ∧ budget g.bs ≤ u.grade ∧ exponent g.fs ≤ u.power := by
  have lo : 0 < D*ell n^2 := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n))
  have le : t ≤ rounds n D f := by
    apply Nat.le_of_mul_le_mul_right _ lo
    rw [rounds,Nat.add_mul]
    by_cases ht : t < 2
    · have ht' := Nat.mul_le_mul_right (D*ell n^2) (show t ≤ 2 by omega)
      omega
    have hsub : t-2 ≤ f/(D*ell n^2) := by
      rw [Nat.le_div_iff_mul_le lo,Nat.sub_mul]
      exact Nat.sub_le_iff_le_add.mpr h.1
    have ht' := Nat.mul_le_mul_right (D*ell n^2) hsub
    rw [Nat.sub_mul] at ht'
    omega
  simp only [units,h.2.1,h.2.2.1,h.2.2.2.1]
  exact ⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _,
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _⟩

def numberingOf (s : Schedule S) (nd : s.entries.Nodup) : Fin s.size ≃ S :=
  Equiv.ofBijective s.entries.get
    ⟨fun _ _ h => nd.get_inj_iff.mp h,fun x => List.mem_iff_get.mp (s.covers x)⟩

def placeIn (p : Fin N ≃ S) : Layer.Layout (Fin N) S where
  put := p
  get x := some (p.symm x)
  read i := congrArg some (p.symm_apply_apply i)
  inv _ _ h := (p.eq_symm_apply).mp (Option.some.inj h).symm

theorem install (s : Schedule S) (nd : s.entries.Nodup) (p : Fin N ≃ S)
    (g : Program hm n D N) (small : g.Small (n^29))
    (u : Limit) (ok : g.fs.length ≤ u.steps ∧ budget g.bs ≤ u.grade ∧ exponent g.fs ≤ u.power) :
    ∃ y : ChainRows.Program hm n D 7 (width n) (n^29) s true u,
      ∀ (v : S → K hm) i, Layer.run (raw y.fs) v (p i) =
        Layer.run (raw g.fs) (v ∘ p) i := by
  have fd : (Schedule.fin N).entries.Nodup := List.nodup_finRange _
  let f := g.embed (placeIn p) s fd nd
  have bits : f.Small (n^29) := small.embed _ _ _ _
  refine ⟨⟨f.fs,?_,?_,bits,fun _ => ⟨f,rfl,?_⟩⟩,
    fun v i => congrFun (Graded.read (placeIn p) g.fs v) i⟩
  · simpa [f,Graded.embed] using ok.1
  · simpa [f,Graded.embed,exponent,Graded.embedStep,Function.comp_def] using ok.2.2
  · simpa [f,Graded.embed,budget,Graded.embedBand,Function.comp_def] using ok.2.1

theorem program (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (columns (radix n) l) ↪ S)
    {s : Schedule S} (enough : b*padded n D*(wires (grid n l) (columns (radix n) l)).length ≤ s.size)
    (nd : s.entries.Nodup) :
    let z := (BodyColumns.actual b₀ res hl small).left (BodyColumns.room res hl)
      (padded_group res l hl).cap
    ∃ g : ChainRows.Program res.1 n D 7 (width n) (n^29) s true (due n D (paddedAt w) l),
      ∀ (v : S → K res.1) (a : B) (j : Fin (reserved n D)) (data : PackedRestriction.Slot → K res.1),
        (∀ t, v (src (a,j,t)) = z.load data t) →
        ∀ t, Layer.run (raw g.fs) v (dst (a,j,t)) =
          Layer.run (raw z.fs) (z.load data) t := by
  let q := numberingOf s nd
  obtain ⟨t,g,c,r⟩ := actual b₀ res hl small e
    (src.trans q.symm.toEmbedding) (dst.trans q.symm.toEmbedding) enough
  obtain ⟨y,eval⟩ := install s nd q g c.2.2.2.2 _ (c.le (positive b₀))
  intro z
  refine ⟨y,?_⟩
  intro v i j data h t
  have le := r (v ∘ q) i j data (by
    intro u
    change v (q (q.symm (src (i,j,u)))) = _
    rw [q.apply_symm_apply]
    exact h u) t
  have ok := eval v (q.symm (dst (i,j,t)))
  rw [q.apply_symm_apply] at ok
  exact ok.trans le

end
end ThinMatmul.IntegralAlgebra.ColumnX
