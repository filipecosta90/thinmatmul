import RoutePhase

namespace ThinMatmul.LiveCap.Inventory
open IntegralAlgebra (E K extension)
open LiveChart (operator operator_entry operator_off operator_linear)
open BlockVariance.Reader (Space)
open ReaderPolicy (WindowData)
open PackedHistory (History execute)
open PackedBranch.Parallel.Physical (basis)
open scoped Classical
noncomputable section
variable {X Y Z : Type} {m s N : ℕ} {hm : 0 < m} {g : X → ℝ}
    (W : WindowData (E m) N s g) (v : List (List ℕ)) (B : Schedule X) (tick : ℕ)
    (key : W.X) (story : History (W.setup key).batches)

def occupied (key : W.X) (story : History (W.setup key).batches) (x : Space (W.readers key)) :=
  (W.setup key).Phase ((W.setup key).canonical story) story tick x

theorem supported (xo : Space (W.readers key))
    (good : occupied W (tick+1) key story xo)
    (j : X) (nz : operator hm W (execute (W.setup key).policy story) B tick
      (basis (some (W.part.put key xo))) j ≠ 0) :
    ∃ xi : Space (W.readers key), occupied W tick key story xi ∧ W.part.put key xi = j := by
  have test (k : W.X) (xi : Space (W.readers k)) (put : W.part.put k xi = j) :
      ∃ xi : Space (W.readers key), occupied W tick key story xi ∧ W.part.put key xi = j := by
    subst j
    by_cases eq : key = k
    · subst k
      rw [operator_entry hm W B tick key story xo xi] at nz
      exact ⟨xi,(W.setup key).phase_at _ story tick xo xi good
        (fun zero => nz ((congrArg (extension hm).h.map zero).trans (extension hm).h.zero)),rfl⟩
    · exact (nz (operator_off hm W _ B tick _ _ eq xo xi)).elim
  exact test _ _ (W.part.right j)

def Covers (xs : List Y) (p : Y → Option X) (ys : List Z) (q : Z → Option X) : Prop :=
  ∀ y ∈ ys, ∃ (key : W.X) (story : History (W.setup key).batches),
    v = execute (W.setup key).policy story ∧
    ∃ xo : Space (W.readers key),
      q y = some (W.part.put key xo) ∧ occupied W (tick+1) key story xo ∧
      ∀ xi : Space (W.readers key), occupied W tick key story xi →
        ∃ x ∈ xs, p x = some (W.part.put key xi)

theorem off_rows {xs : List Y} {p : Y → Option X} {ys : List Z} {q : Z → Option X}
    (ok : Covers W v tick xs p ys q) :
    ∀ y ∈ ys, ∀ z, (∀ x ∈ xs, p x ≠ some z) →
        operator hm W v B tick (basis (q y)) z = 0 := by
  intro y hy z missing
  obtain ⟨key,story,rfl,xo,hq,valid,cover⟩ := ok y hy
  rw [hq]
  apply Classical.byContradiction
  intro nz
  obtain ⟨xi,active,rfl⟩ := supported W B tick key story xo valid z nz
  obtain ⟨x,hx,hp⟩ := cover xi active
  exact missing x hx hp

end
end ThinMatmul.LiveCap.Inventory
