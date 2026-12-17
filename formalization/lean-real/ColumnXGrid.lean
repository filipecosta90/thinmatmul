import ColumnXScale
import ColumnXDirections

/-! The three column families share one array. Its visible part may have
different input and output placements. The final normalization also
clears every reserved output outside the occupied grid. -/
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

abbrev GridAddr (B : Type) (n D : ℕ) (R : Dimensions) (d : ℕ) :=
  B × Fin (reserved n D) × Wire R d

theorem wires_le (cap : Within d P R) : (wires P d).length ≤ (wires R d).length := by
  rw [← List.length_map (f:=embed cap)]
  exact ((wires_nd P d).map (embed_inj cap)).length_le_of_subset fun _ _ => wires_all ..

def gridPort {l : List (Axis hm)} (cap : Within d P R)
    (dst : GridAddr B n D R d ↪ Fin N) (e : Wire P d ≃ coords l) :
    Address l B n D ↪ Fin N where
  toFun a := dst (a.1,a.2.1,embed cap (e.symm a.2.2))
  inj' := by
    intro x y h
    obtain ⟨u,v⟩ := Prod.mk.inj (dst.injective h)
    obtain ⟨w,t⟩ := Prod.mk.inj v
    exact Prod.ext u (Prod.ext w (e.symm.injective (embed_inj cap t)))

def keep (cap : Within d P R) (out : GridAddr B n D R d ↪ Fin N) (z : Fin N) : Bool :=
  decide (∃ (r : B) (j : Fin (reserved n D)) (t : Wire P d), out (r,j,embed cap t) = z)

theorem keep_active (cap : Within d P R) (out : GridAddr B n D R d ↪ Fin N)
    (a : B) (j : Fin (reserved n D)) (t : Wire P d) :
    keep cap out (out (a,j,embed cap t)) = true :=
  decide_eq_true ⟨a,j,t,rfl⟩

theorem keep_unused (cap : Within d P R) (out : GridAddr B n D R d ↪ Fin N)
    (a : B) (j : Fin (reserved n D)) (z : Wire R d) (ne : ∀ t, embed cap t ≠ z) :
    keep cap out (out (a,j,z)) = false := by
  apply decide_eq_false
  rintro ⟨b,i,t,h⟩
  exact ne t (congrArg (fun x => x.2.2) (out.injective h))

theorem make_place {a : Fin 3} {f : PackedRestriction.Slot → Wire P d → K hm}
    (cap : Within d P R) (z : BodyColumns.Action hm C c n k (valid d A L a) f)
    (p : n = 3*d) (u : k = d)
    (nd : ∀ x ∈ positions d A L a, ∀ y ∈ positions d A L a, z.place x = z.place y → x = y)
    (x : PackedRestriction.Slot) :
    (Grid.make cap z p u nd).place x = embed cap (z.place x) := by
  subst n k
  rfl

variable (s : Supply hm n P d q) (r : Ready hm C c P d q)
    (room : Room A L P d) (cap : Within d P R)

theorem load_at (data : PackedRestriction.Slot → K hm)
    (z : coords (s.left r room).fs) :
    (r.left room cap).load data (embed cap ((s.left r room).source.symm z)) =
      Panel.total (positions d A L 0) (fun i =>
        data i * hit ((s.left r room).source ((r.X room).place i)) z) := by
  rw [Grid.using_load]
  apply Panel.total_congr
  intro i _
  rw [Ready.left,make_place]
  have e : embed cap ((r.X room).place i) = embed cap ((s.left r room).source.symm z) ↔
      (s.left r room).source ((r.X room).place i) = z :=
    (embed_inj cap).eq_iff.trans ((s.left r room).source.eq_symm_apply)
  simp only [hit,e]



/-- Active or unused, every output wire agrees with the corresponding
dense reference transform. Unrelated cells at the input are arbitrary. -/
def Computes (g : Program hm n D N) (src dst : GridAddr B n D R d ↪ Fin N) : Prop :=
  ∀ (v : Fin N → K hm) (a : B) (j : Fin (reserved n D)) (data : PackedRestriction.Slot → K hm),
    (∀ z, v (src (a,j,z)) = (r.left room cap).load data z) →
    ∀ z, Layer.run (raw g.fs) v (dst (a,j,z)) =
      Layer.run (raw (r.left room cap).fs) ((r.left room cap).load data) z

def Cost (g : Program hm n D N) (d f t : ℕ) : Prop :=
  t*(D*ell n^2) ≤ f + 2*(D*ell n^2) ∧
  g.fs.length = 6*f+4*t+1 ∧ exponent g.fs = (6*f+2*t)*radius n+d ∧
  budget g.bs = (8*ell n+2)*t+1 ∧ g.Small (n^29)

include s in
theorem build (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n)
    (pos : 0 < D) (bits : SmoothOrders.commonBits n*d ≤ n^29)
    (e : B ≃ Fin b) (src dst : GridAddr B n D R d ↪ Fin N)
    (enough : b*padded n D*(wires R d).length ≤ N) :
    ∃ (t : ℕ) (g : Program hm n D N),
      Cost g d (factors P d) t ∧ Computes r room cap g src dst := by
  let a := s.left r room
  obtain ⟨t,ht,real⟩ := realize a.fs hn hu small pos a.good
  have fit : b*padded n D*volume a.fs ≤ N := by
    rw [a.volume_eq (wires P d) (wires_nd ..) (wires_all P d)]
    exact (Nat.mul_le_mul_left _ (wires_le cap)).trans enough
  obtain ⟨f,nf,ef,wf,bf,act⟩ :=
    real _ _ _ e (gridPort cap src a.source) (gridPort cap dst a.target) fit
  let mask := normal n D a.scalar (keep cap dst)
  refine ⟨t,f.append mask,⟨?_,?_,?_,?_,bf.append (normal_small n D a.scalar _ a.value small bits)⟩,?_⟩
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
