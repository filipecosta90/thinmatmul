import PrintMask
import PrintParts

/-! Compile the entire list of matrix columns and its final normalization. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
variable {P A L R : Dimensions} {d C c : ℕ} {q : Table (K hm) P d}



def compileGrid (s : Supply hm n P d q) (r : Ready hm C c P d q)
    (room : Room A L P d) (cap : Within d P R) (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n)
    (pos : 0 < D) (bits : SmoothOrders.commonBits n*d ≤ n^29)
    (e : B ≃ Fin b) (src dst : GridAddr B n D R d ↪ Fin N)
    (enough : b*padded n D*(wires R d).length ≤ N) :
    {z : Ribbon hm (Fin N) (width n) // ∃ (t : ℕ) (g : Program hm n D N), Replays z g ∧
      Cost g d (factors P d) t ∧ Computes r room cap g src dst} := by
  let a := s.left r room
  let p := runParts a.fs hn hu small pos a.tests a.good
  have fit : b*padded n D*volume a.fs ≤ N := by
    rw [a.volume_eq (wires P d) (wires_nd ..) (wires_all P d)]
    exact (Nat.mul_le_mul_left _ (wires_le cap)).trans enough
  let c := p.2.val _ _ _ e (gridPort cap src a.source) (gridPort cap dst a.target) fit
  refine ⟨(lastStep n a.scalar (mask cap e dst)).seq c.val,?_⟩
  rw [mask_eq]
  obtain ⟨f,rp,nf,ef,wf,bf,act⟩ := c.property
  have ht := p.2.property
  let t := p.1
  change t * _ ≤ _ at ht
  change f.fs.length = 6 * a.fs.length + 4 * t at nf
  change exponent f.fs = (6 * a.fs.length + 2 * t) * radius n at ef
  let mask := normal n D a.scalar (keep cap dst)
  refine ⟨t,f.append mask,rp.seq (lastStep_ok ..),⟨?_,?_,?_,?_,bf.append (normal_small n D a.scalar _ a.value small bits)⟩,?_⟩
  · rwa [a.len] at ht
  · rw [show (f.append mask).fs = f.fs ++ mask.fs from rfl,List.length_append,nf,a.len]
    rfl
  · have exp : exponent (f.append mask).fs = exponent f.fs + exponent mask.fs := by
      simp only [Graded.append,exponent,List.map_append,List.sum_append]
    rw [exp,ef,a.len]
    change _ + (d + 0) = _
    rw [Nat.add_zero]
  · rw [Graded.cost,wf]
    rfl
  · intro v i j data hv z
    rw [show raw (f.append mask).fs = raw f.fs ++ raw mask.fs from List.map_append,
      Layer.run_append,show mask = _ from (rfl : mask = normal n D a.scalar (keep cap dst)),
      normal_run]
    by_cases used : ∃ y, embed cap y = z
    · obtain ⟨y,rfl⟩ := used
      rw [keep_active,ite_eq_left rfl,Grid.active]
      have run := act v i j (a.target y)
      change Layer.run (raw f.fs) v (dst (i,j,embed cap (a.target.symm (a.target y)))) =
        tensor a.fs (fun z => v (src (i,j,embed cap (a.source.symm z)))) (a.target y) at run
      simp only [Equiv.symm_apply_apply,hv] at run
      rw [run]
      refine Eq.trans ?_ (a.sum (positions d A L 0) (fun _ hi => hi) data y)
      exact congrArg (fun u => a.scalar.raw * tensor a.fs u (a.target y))
        (funext (load_at s r room cap data))
    · have ne : ∀ y, embed cap y ≠ z := fun y h => used ⟨y,h⟩
      rw [keep_unused cap dst i j z ne,Grid.unused _ _ _ ne]
      rfl

end
end ThinMatmul.IntegralAlgebra.ColumnX
