import IntegralReservations
import ThinMatmul.IntegralListCombine

/-!
# Projecting and combining the integral short lists in Appendix H

The finite tensor T may have arbitrary rectangular dimensions.
Each choice of orders comes with its own coefficient ring, basis
and cleared list. The resulting integer formula uses all ordinary
entries just once in the list of available first forms.
-/
namespace ThinMatmul.IntegralList
open Finset MultiTensor SmoothOrders
universe u
variable {T : Tensor ℤ} [DecidableEq T.X] {ι : Type} [Fintype ι] {n H : ℕ}

structure Cleared (T : Tensor ℤ) [DecidableEq T.X] (m : ℕ) where
  algebra : Type u
  ring : Lean.Grind.CommRing algebra
  dim : ℕ
  fits : dim ≤ m
  basis : @Copies.Coordinates ℤ algebra _ ring dim
  products : ℕ
  extra : ℕ
  exponent : ℕ
  list : ListForm algebra T products extra
  correct : letI := ring
            list.multiple basis.embed ((m^exponent : ℕ) : ℤ)

def Cleared.piece {m : ℕ} (D : Cleared T m) (c : ℤ) : Piece T :=
  letI := D.ring
  ⟨D.products*(D.dim*D.dim), D.extra*D.dim, D.list.project D.basis,
    ((m^D.exponent : ℕ) : ℤ), c, D.list.projection D.basis D.correct⟩

theorem project_and_merge (m : ι → ℕ) (D : ∀ i, Cleared.{u} T (m i)) (c : ι → ℤ)
    (one : ∑ i, ((m i^(D i).exponent : ℕ):ℤ)*c i = 1) :
    ∃ F : ListForm ℤ T (∑ i, (D i).products*((D i).dim*(D i).dim))
      (∑ i, (D i).extra*(D i).dim), F.multiple id 1 := by
  classical
  let l := univ.toList.map fun i => (D i).piece (c i)
  have h : weight l = 1 := by
    rw [weight,ScanCircuit.sumOn,show l = _ from rfl,List.map_map,Finset.sum_map_toList]
    simpa [Cleared.piece,Function.comp_def,mul_comm] using one
  have hp : (l.map Piece.products).sum =
      ∑ i, (D i).products*((D i).dim*(D i).dim) := by
    unfold l
    rw [List.map_map,Finset.sum_map_toList]; rfl
  have he : (l.map Piece.extra).sum = ∑ i, (D i).extra*(D i).dim := by
    unfold l
    rw [List.map_map,Finset.sum_map_toList]; rfl
  have out : ∃ F : ListForm ℤ T (l.map Piece.products).sum (l.map Piece.extra).sum,
      F.multiple id 1 := ⟨merge l,h ▸ combined l⟩
  rw [hp,he] at out
  exact out

theorem selected_list (L : ι → ℕ) (m : choices n → ℕ) (w : choices n → ι → ℕ)
    (spec : ∀ p, Reserved n H L p.val (m p) (w p))
    (D : ∀ p, Cleared.{u} T (m p)) :
    ∃ F : ListForm ℤ T (∑ i, (D i).products*((D i).dim*(D i).dim))
      (∑ i, (D i).extra*(D i).dim), F.multiple id 1 := by
  classical
  have bezout := combine_orders L m w spec
  let e := fun p => (D p).exponent
  obtain ⟨c,one,_⟩ := bezout e (univ.sup e) (fun i => le_sup (f := e) (mem_univ i))
  exact project_and_merge m D c one

theorem integral_list (L : ι → ℕ) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (range : ∀ i, n^22 ≤ L i ∧ L i ≤ H)
    (make : ∀ (p : choices n) (m : ℕ) (w : ι → ℕ),
      Reserved n H L p.val m w → Cleared.{u} T m) :
    ∃ (m : choices n → ℕ) (w : choices n → ι → ℕ)
      (h : ∀ p, Reserved n H L p.val (m p) (w p)),
      let D := fun p => make p (m p) (w p) (h p)
      ∃ F : ListForm ℤ T (∑ i, (D i).products*((D i).dim*(D i).dim))
        (∑ i, (D i).extra*(D i).dim), F.multiple id 1 := by
  classical
  obtain ⟨m,w,h,_⟩ := integral_reservations L hn hh room range
  let D := fun p => make p (m p) (w p) (h p)
  exact ⟨m,w,h,selected_list L m w h D⟩

end ThinMatmul.IntegralList
