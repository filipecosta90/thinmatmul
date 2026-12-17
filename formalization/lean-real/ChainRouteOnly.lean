import ChainRouteKeys

/-! Recover the monomial and both index values uniquely at every
occupied position. Conversely, these values and the current digit
word specify a unique position inside the fixed residue key. -/
namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History)
open WindowShear (coordLabels)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N t s : ℕ} {l : List (Reader R N)}
    {a : Reader R N} {S : Setup l} {i : Cursor a l} {q : Word l}
    {v : History S.batches} {x y : Space l} {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ}

theorem Image.collect (h : S.Image q v t x M U) (g : S.Image q v t x M' U')
    (len : l.length = s) : M = M' ∧ U = U' := by
  have both (j : Fin s) : M j = M' j ∧ ∀ b, U b j = U' b j := by
    let i := Cursor.fromFin l (Fin.cast len.symm j)
    have p : i.index = j.val := Cursor.index_fromFin l _
    obtain ⟨a,e,m,f⟩ := (h i j p).2
    obtain ⟨b,d,n,g⟩ := (g i j p).2
    have eq := (S.station i q t (i.read x).1).chart.put_inj a b (e.trans d.symm)
    subst b
    refine ⟨m.symm.trans n,fun b => ?_⟩
    let c := Shared.front S.leg i.index S.policy v t
    have same := (f (c != b)).symm.trans (g (c != b))
    change U (c != (c != b)) j = U' (c != (c != b)) j at same
    rw [show (c != (c != b)) = b by cases c <;> cases b <;> rfl] at same; exact same
  exact ⟨funext fun j => (both j).1,funext fun b => funext fun j => (both j).2 b⟩

theorem local_eq {y z : Local a} {m : ℕ} {u : Bool → ℕ}
    (h : S.Records i q v t y m u) (g : S.Records i q v t z m u)
    (eq : y.1 = z.1) : y = z := by
  obtain ⟨l,y⟩ := y
  obtain ⟨b,z⟩ := z
  change l = b at eq
  subst b
  obtain ⟨a,p,m₁,k⟩ := h.2
  obtain ⟨b,r,m₂,q⟩ := g.2
  have same : a = b := Prod.ext (Fin.ext ((k false).trans (q false).symm))
    (Prod.ext (Fin.ext ((k true).trans (q true).symm)) (Subtype.ext (Fin.ext (m₁.trans m₂.symm))))
  exact congrArg (Sigma.mk l) (p.symm.trans ((congrArg (S.station i _ t l).chart.put same).trans r))

theorem by_reads (l : List (Reader R N)) (x y : Space l)
    (e : ∀ {a} (i : Cursor a l), i.read x = i.read y) : x = y := by
  induction l with
  | nil => rfl
  | cons a l ih => exact Prod.ext (e .here) (ih x.2 y.2 (fun i => e (.later a i)))

theorem label_at (i : Cursor a l) (x : Space l) :
    i.label (coordLabels (roots l) x) = (i.read x).1 := by
  induction i with
  | here => rfl
  | later _ _ ih => exact ih x.2

theorem Image.agree (h : S.Image q v t x M U) (g : S.Image q v t y M U)
    (len : l.length = s) (same : coordLabels (roots l) x = coordLabels (roots l) y) :
    x = y := by
  apply by_reads
  intro a i
  let j : Fin s := ⟨i.index,by rw [←len];exact i.list_location.choose⟩
  apply local_eq (h i j rfl) (g i j rfl)
  rw [←label_at i x,←label_at i y,same]

theorem Image.phase (h : S.Image q v t x M U) (len : l.length = s) : S.Phase q v t x := by
  intro a i
  let j : Fin s := ⟨i.index,by rw [←len];exact i.list_location.choose⟩
  obtain ⟨past,p,put,_⟩ := h i j rfl
  exact ⟨past,p,put⟩

end
end ThinMatmul.ReaderPolicy.Setup
