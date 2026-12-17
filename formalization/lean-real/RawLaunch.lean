import RawSupply
import RawCast

/-! Finish a raw bank on the ordinary keys together with the outputs
of the table program. Original keys cross every intervening link. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 500000

namespace ThinMatmul.RawPort
open Addressed Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
open GroupedRect.Combine GroupedCopies IntegralList FiniteFormula
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {p q W d x y z r e u v : ℕ} {I O : Type}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

def finishBank (A : Safe ok I) (s : Schedule O) (nd : s.entries.Nodup)
    (Y : (I → K) → O → K) (out : ∀ o, A.Has (fun x => Y x o))
    (a : State A p) (b : ∀ o, Read (out o).val q) :
    RawCode (A.finish s nd Y out).val (cap p + q) :=
  a.bank.ports s nd _ (fun i => (b i).out) (fun i => (b i).hit) (fun i => (b i).fee)

structure FirstRun {K : Type w} {u v d x y e : ℕ}
    (G : Network K (Inputs u v d x y) (Rows u v d x y e)) (t : ℕ) where
  code : RawCode G t
  inputs : G.inputs = (grid u v).pair (blocks d x y)
  outputs : G.outputs = (grid u v).pair (keys d x y e)

def firstNetwork (F : ListForm K (Target d x y z) r e)
    (ready : ∀ D : Safe ok (Inputs u v d x y), (∀ i, D.Has (fun X => X i)) →
      D.Builds W (fun V => ∀ (p : Grid u v) (i : Fin e), V.Has (fun X =>
        sumOn (blocks d x y).entries (fun j => F.extra i j * X (p,j)))))
    (run :
      let s := (grid u v).pair (blocks d x y)
      let hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
      let D := Safe.start ok s hs
      let b := ready D (Safe.initial ok s hs)
      Built b p q × (∀ j i, Read (b.result j i).val (p+q))) :
    FirstRun (Addressed.first_network F W ready).val (cap (p+q) + (p+q+1)) := by
  unfold Addressed.first_network
  dsimp (config := {iota := false,proj := false}) only at run ⊢
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let D := Safe.start ok s hs
  generalize ready D (Safe.initial ok s hs) = build at run ⊢
  obtain ⟨V,hv,dv,out⟩ := build
  dsimp only at run ⊢
  refine ⟨?_,run.1.inputs.symm,rfl⟩
  apply finishBank _ _ _ _ _ run.1.state
  rintro ⟨g,i⟩
  cases i with
  | inl i =>
    let slot := Safe.initial ok s hs (g,i)
    let keep := run.1.keep (x:=slot) (Read.ret _)
    exact (keep.widen (by omega)).cast (by
      symm
      apply mp_val
      funext X
      exact (ordinary F X g i).symm)
  | inr i =>
    exact (run.2 g i).widen (by omega)

end ThinMatmul.RawPort
