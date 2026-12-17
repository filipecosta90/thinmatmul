import RawTable
import RawSpec

/-! Compose the query charges. Each polynomial is independent of the
chosen gap, decoder mask, coefficients and alphabet. -/
set_option autoImplicit false
namespace ThinMatmul.RawPort
open Cascade.Compile (Poly)

theorem tableFee_poly {f : ℕ → ℕ} (p : Poly f) : Poly (fun i => tableFee (f i)) := by
  have c := Poly.constant
  have a := p.add (c 1)
  have b := p.mul (a.add (c 1))
  have r := (b.add a).add (c 4)
  have s := (p.mul r).add (c 8)
  have e := (((c 4).mul p).add p).add (c 1)
  have m := ((((p.mul (e.add (c 1))).add a).add (p.mul (s.add (c 1)))).add a).add b
  have h := p.add (c 8)
  have u := (h.add (p.mul (m.add (c 1)))).add h
  have k := (((b.add a).add u).add u).add h
  have t := (a.mul (k.add (c 1))).add (p.add (c 2))
  exact (p.mul (t.add (c 1))).add ((p.mul (a.mul (p.add p))).add (c 1))

def firstRate (M : ℕ) := tableFee (common M) + wiringFee M + M
def firstLimit (M : ℕ) := networkFee (firstRate M)

theorem firstLimit_poly {f : ℕ → ℕ} (p : Poly f) : Poly (fun i => firstLimit (f i)) :=
  networkFee_poly (((tableFee_poly (common_poly p)).add (wiringFee_poly p)).add p)

open WindowPower WeightedScan Layer GroupedRect
universe w v
def TableSupply.widen {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
    {S J : Type} [DecidableEq S] [DecidableEq J] {P B t : Nat}
    {F : Type v} [Lean.Grind.Field F] [LE F] [DecidableLE F] {γ R : F}
    {a : Unpadded.Layout J S} {fs : List (Layer.Step K S P)}
    {bs : List (WindowPower.Band S F)} {n : Nat} {c : Code K γ R t}
    {edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2}
    {dec : Addressed.Decoders ok c} {M L : ℕ}
    (g : TableSupply ok a fs bs n c edges dec B M) (le : M ≤ L) :
    TableSupply ok a fs bs n c edges dec B L := by
  intro U A X ins p bank get
  let r := g A X ins bank get
  exact ⟨r.1.widen le,fun i j k => (r.2 i j k).widen (Nat.add_le_add_left le _)⟩

end ThinMatmul.RawPort
