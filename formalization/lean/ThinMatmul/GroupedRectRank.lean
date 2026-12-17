import ThinMatmul.GroupedRectCost

/-! Specialize the tensor restriction to a single output and choose a
key for each listed wire. No filler key is needed for unlisted wires. -/
namespace ThinMatmul.GroupedRect
open Lean.Grind ScanCircuit MultiTensor OuterBlocks FiniteFormula
universe w
variable {K : Type w} [CommRing K] {a b k g : Nat}

theorem rectangular_sum (x : Grid a b → K) (y : Grid b k → K) (o : Grid a k) :
    sumOn (grid a b).entries (fun i => x i *
      sumOn (grid b k).entries (fun j => y j * (matrix K a b k).coeff i j o)) =
      sumOn (List.finRange b) (fun j => x (o.1,j)*y (j,o.2)) := by
  rw [show (grid a b).entries = PackedDigit.cross (List.finRange a) (List.finRange b) from rfl,
      pair_sum]
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) o.1 (List.mem_finRange _)
    (fun r => sumOn (List.finRange b) (fun t => x (r,t)*y (t,o.2))))
  apply congr_sum
  intro r _
  rw [mul_sum]
  apply congr_sum
  intro t _
  conv => rhs; rw [← pick _ grid_nd (t,o.2) ((grid b k).covers _) y]
  simp only [mul_sum]
  apply congr_sum
  intro j _
  simp only [OuterBlocks.matrix,delta,Prod.ext_iff]
  grind

theorem attached {I : Type} (l : List I) (f : I → K) :
    sumOn l.attach (fun i => f i.val) = sumOn l f := by
  simp [sumOn]

abbrev Listed (r : Rank (matrix K a b k)) := {w : r.Wire // w ∈ r.wires}

theorem from_rank (r : Rank (matrix K a b k)) (h : FirstList r g) :
    ∃ F : Recipe K a b k (Fin g) (Listed r), F.Correct ∧
      F.pool.size = g ∧ F.wires.size = r.terms ∧ F.wires.entries.Nodup := by
  obtain ⟨L,cover⟩ := h
  let key (q : Listed r) := Classical.choose (cover q.val q.property)
  let F : Recipe K a b k (Fin g) (Listed r) :=
    { pool := Schedule.fin g
      distinct := List.nodup_finRange _
      wires := ⟨r.wires.attach,List.mem_attach _⟩
      key := key
      first := L
      right q j := r.formula.maps.right j q.val
      decode o q := r.formula.maps.out o q.val }
  refine ⟨F,?_,by simp [F],by simp [F,Schedule.size,Rank.terms],?_⟩
  · intro x y o
    letI := r.eq
    let l (w : r.Wire) := sumOn (grid a b).entries (fun i => x i * r.formula.maps.left i w)
    let t (w : r.Wire) := sumOn (grid b k).entries (fun j => y j * r.formula.maps.right j w)
    refine Eq.trans ?_ (rectangular_sum x y o)
    refine Eq.trans ?_ (show (diag K r.wires).form l t (r.formula.maps.out o) = _ from ?_)
    · rw [diag_form r.wires r.distinct,← attached r.wires]
      apply congr_sum
      intro q _
      have h₁ : ScanCircuit.dot (grid a b).entries F.first (F.key q) x = l q.val := by
        apply congr_sum
        intro i hi
        change L (key q) i * x i = _
        rw [← Classical.choose_spec (cover q.val q.property) i hi]
        exact CommSemiring.mul_comm ..
      have h₂ : ScanCircuit.dot (grid b k).entries F.right q y = t q.val :=
        congr_sum _ (fun _ _ => CommSemiring.mul_comm ..)
      rw [h₁,h₂]
      exact CommSemiring.mul_comm ..
    · unfold l t
      erw [Tensor.left_sum _ _ x r.formula.maps.left]
      apply congr_sum
      intro i hi
      erw [Tensor.right_sum _ _ y r.formula.maps.right]
      exact congrArg (x i * ·) (congr_sum _ (fun j hj =>
        congrArg (y j * ·) (r.formula.valid i hi j hj o ((grid a k).covers o))))
  · have nd : (r.wires.attach.map Subtype.val).Nodup := by simpa using r.distinct
    exact List.Pairwise.of_map _ (fun _ _ ne e => ne (congrArg Subtype.val e)) nd

end ThinMatmul.GroupedRect
