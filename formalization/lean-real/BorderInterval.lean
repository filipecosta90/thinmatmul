import BorderCopies

/-! Dynamic subdivision on whole binary histories. The operator at one
split already separates that node. Composition propagates the separation
through subsequent, history-dependent choices of the held leg. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {A B D : Tensor K}

@[reducible] def empty (K : Type u) : Tensor K where
  L := Empty
  M := Empty
  R := Empty
  val := nofun

def collect : List (Tensor K) → Tensor K
  | [] => empty K
  | T :: ts => T.sum (collect ts)

theorem Deg.extend (A : Tensor K) : Deg A (A.sum (empty K)) := by
  refine Deg.select (Sum.elim id Empty.elim) (Sum.elim id Empty.elim) (Sum.elim id Empty.elim) ?_
  rintro (_|i) (_|j) (_|k) <;> first | rfl | contradiction

theorem Deg.assoc_sum (A B D : Tensor K) :
    Deg (A.sum (B.sum D)) ((A.sum B).sum D) := by
  refine Deg.select ((Equiv.sumAssoc _ _ _) ) (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) ?_
  rintro ((_ | _) | _) ((_ | _) | _) ((_ | _) | _) <;> rfl

theorem Deg.flatten (l r : List (Tensor K)) :
    Deg ((collect l).sum (collect r)) (collect (l++r)) := by
  induction l with
  | nil => exact Deg.dropL .. 
  | cons a l ih =>
    rw [List.cons_append,collect,collect]
    refine Deg.trans (B:=a.sum ((collect l).sum (collect r)))
      ?_ ((Deg.refl _).sum ih)
    refine Deg.select (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
      (Equiv.sumAssoc _ _ _).symm ?_
    rintro (_|(_|_)) (_|(_|_)) (_|(_|_)) <;> rfl

structure Policy (K : Type u) where
  tree : Tree
  task : List Bool → Option Move
  value : List Bool → Tensor K

namespace Policy
variable (P : Policy K)
def child (b : Bool) : Policy K where
  tree := P.tree.child b
  task w := P.task (b::w)
  value w := P.value (b::w)

def condition (w : List Bool) : Prop :=
  let a := P.tree w
  match P.task w with
  | none => a.left = 1 ∧ Deg (P.value w) (P.value (w++[false]))
  | some m => Deg (P.value w) (m.before K a.held) ∧
      ∀ b, Deg (m.after K a.held b) (P.value (w++[b]))

def Legal (s : ℕ) := ∀ w : List Bool, w.length < s → P.condition w

def paths (P : Policy K) : ℕ → List (List Bool)
  | 0 => [[]]
  | s+1 =>
    let branch (b : Bool) := ((P.child b).paths s).map (b :: ·)
    match P.task [] with
    | none => branch false
    | some _ => branch false ++ branch true

omit [Field K] in
theorem lengths (s : ℕ) (w : List Bool) (hw : w ∈ P.paths s) : w.length = s := by
  induction s generalizing P w with
  | zero => simp [paths] at hw;subst w;rfl
  | succ s ih =>
    have next (b) (h : w ∈ ((P.child b).paths s).map (b::·)) : w.length = s+1 := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      rw [List.length_cons,ih _ v hv]
    rw [paths] at hw
    cases h : P.task [] with
    | none => exact next false (by simpa [h] using hw)
    | some m =>
      have t := List.mem_append.mp (show w ∈ ((P.child false).paths s).map (false::·) ++
        ((P.child true).paths s).map (true::·) by simpa [h] using hw)
      exact t.elim (next false) (next true)

def advance (V : Box) (b : Bool) : Box :=
  match P.task [] with
  | none => V
  | some m => (P.tree []).paid (m.p+1) V b

def raw (P : Policy K) (V : Box) : List Bool → Box
  | [] => V
  | b::w => (P.child b).raw (P.advance V b) w

def final (V H L : Box) (w : List Bool) :=
  let N := P.tree.count H w
  source (P.value w) (returns (P.raw V w) N L) (volume N)

def bundle (s : ℕ) (V H L : Box) (take : List Bool → Bool) :=
  ((P.paths s).filter take).map (P.final V H L)

theorem part (s : ℕ) (V H L : Box) (take : List Bool → Bool) (b : Bool) :
    ((((P.child b).paths s).map (b::·)).filter take).map (P.final V H L) =
      (P.child b).bundle s (P.advance V b) ((P.tree []).size H b) L (fun w => take (b::w)) := by
  rw [List.filter_map,List.map_map]
  rfl

omit [Field K] in
theorem silent (H : Box) (h : (P.tree []).left = 1) : (P.tree []).size H false = H := by
  funext i
  simp [Node.size,Node.cut,h]
  rintro rfl
  rfl

theorem play (s : ℕ) (legal : P.Legal s) (V H L : Box) (take : List Bool → Bool) :
    Deg (staged (P.value []) V H L) (collect (P.bundle s V H L take)) := by
  induction s generalizing P V H take with
  | zero =>
    by_cases ht : take [] = true
    · simp only [bundle,paths,List.filter_cons,ht,ite_true,List.filter_nil,List.map_cons,
        List.map_nil,collect]
      exact (leaf ..).trans (Deg.extend _)
    simp only [bundle,paths,List.filter_cons,ht,Bool.false_eq_true,ite_false,List.filter_nil,
      List.map_nil,collect]
    exact Deg.select Empty.elim Empty.elim Empty.elim (fun i => nomatch i)
  | succ s ih =>
    have next (b : Bool) : (P.child b).Legal s :=
      fun w hw => legal (b::w) (by simpa)
    have step (b : Bool) :
        Deg (staged ((P.child b).value []) (P.advance V b) ((P.tree []).size H b) L)
          (collect (((((P.child b).paths s).map (b::·)).filter take).map (P.final V H L))) := by
      rw [P.part]
      exact ih _ (next b) _ _ _
    have h := legal [] (by simp)
    unfold condition at h
    unfold bundle
    rw [paths]
    cases e : P.task [] with
    | none =>
      simp only [e] at h
      have k := step false
      rw [P.silent H h.1,advance,e] at k
      exact (((h.2.keep _).keep _).keep _).trans k
    | some m =>
      simp only [e] at h
      have l := step false
      have r := step true
      rw [advance,e] at l r
      simp only [List.filter_append,List.map_append]
      refine Deg.trans ?_ (Deg.flatten ..)
      refine Deg.trans ?_ (Deg.sum l r)
      have hold (V H : Box) {U U' : Tensor K} (f : Deg U U') :
          Deg (staged U V H L) (staged U' V H L) := (((f.keep _).keep _).keep _)
      refine (hold V H h.1).trans ((m.step K (P.tree []) V H L).trans ?_)
      exact Deg.sum (hold _ _ (h.2 false)) (hold _ _ (h.2 true))

theorem interval (s : ℕ) (legal : P.Legal s) (V H L : Box) (take : List Bool → Bool) :
    (∀ w ∈ P.paths s, ∀ i, |(P.tree.count H w i:ℝ) - H i * P.tree.mass i w| ≤ s) ∧
    Deg (source (P.value []) V (volume (order H L))) (collect (P.bundle s V H L take)) := by
  exact ⟨fun w hw i => (P.lengths s w hw) ▸ P.tree.error H w i,
    (setup ..).trans (P.play s legal V H L take)⟩

end Policy
end ThinMatmul.Border
