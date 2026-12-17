import ThinMatmul.ShortGridTrim

/-! Place the first h² independent products on an h by h grid.
For ordinary keys only the h²*x*y block entries remain. All
exceptional keys are retained, including any which become zero. -/
namespace ThinMatmul.ShortGrid
open Lean.Grind Transpose ScanCircuit MultiTensor GroupedRect FiniteFormula
open GroupedRect.Combine IntegralList GroupedCopies OuterBlocks
universe w
variable {K : Type w} [CommRing K] {d x y z r e h u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

abbrev Key (h x y e : Nat) := Grid (h*x) (h*y) ⊕ Fin e

def project (fit : h*h ≤ d) : Projection (Keys d x y e) (Key h x y e) where
  keys := (grid (h*x) (h*y)).either (Schedule.fin e)
  distinct := Dense.distinct_sum _ _ grid_nd (List.nodup_finRange _)
  index
    | .inl (j,i) => (slot h h j).map (fun w => .inl (Renaming.pack.to (i,w)))
    | .inr j => some (.inr j)
  old
    | .inl q => .inl (port fit (unpair q).1,(unpair q).2)
    | .inr j => .inr j
  back := by
    rintro (⟨j,i⟩|j) k hk
    · obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hk
      have eq := (slot_iff fit _ _).mp hw
      simp [Renaming.pack,unpair,eq]
    · cases hk; rfl

variable (F : ListForm K (Target d x y z) r e) (fit : h*h ≤ d)

noncomputable def base := recipe F (lift (vectorOuter K fit) x y z)

theorem zero : ∀ q, (project fit).index q = none → ∀ i, (base F fit).first q i = 0 := by
  rintro (⟨j,k⟩|q) dead i
  · have hslot : slot h h j = none := by simpa [project] using dead
    refine Eq.trans ?_ (sumOn_zero (K := K) (blocks d x y).entries)
    apply congr_sum
    intro a _
    by_cases hit : a = (j,k)
    · subst a
      simp only [left_entry,coefficient,vectorOuter,reads,hslot,reduceCtorEq,
        ↓reduceIte,Semiring.zero_mul]
    · have missing : F.row (.inl (j,k)) a = 0 := ite_eq_right hit
      erw [missing,Semiring.mul_zero]
  · contradiction

abbrev Wire := Live ((project fit).keep (base F fit))

noncomputable def trim : Recipe K (h*x) (h*y) (1*z) (Key h x y e) (Wire F fit) :=
  (project fit).trim (base F fit)

theorem exact_size : (trim F fit).pool.size = (h*x)*(h*y)+e ∧
    (trim F fit).wires.size ≤ r := by
  constructor
  · simp [trim,Projection.trim,project]
  · exact Nat.le_trans ((project fit).terms (base F fit)) (Nat.le_of_eq (Schedule.size_fin r))

theorem correct (f : Copies.Hom Int K) (ok : F.multiple f.map 1) : (trim F fit).Correct :=
  (project fit).correct _ (Combine.correct F _ f ok) (zero F fit)

theorem maps (B : Batch F u v) :
    ∃ G : (trim F fit).Networks u v,
      G.first.cost = u*v*(x*y*(h*h)) + B.first.cost ∧
      G.right.cost = y*z*h + B.right.cost ∧
      G.decode.cost ≤ B.decode.cost + x*z*d := by
  obtain ⟨G,l,m,n⟩ := compose F _ (vectorPorts K fit) B
  obtain ⟨p,q,r⟩ := vector_cost (K := K) fit
  rw [p] at l
  rw [q] at m
  rw [r] at n
  obtain ⟨lp,mp,np⟩ := (project fit).cost (base F fit) G
  exact ⟨(project fit).networks (base F fit) G,lp.trans l,mp.trans m,
    Nat.le_trans np (Nat.le_of_eq n)⟩

end ThinMatmul.ShortGrid
