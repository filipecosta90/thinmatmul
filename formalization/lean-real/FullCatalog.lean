import FullSearch

/-! A common certificate for the table requested at every area. The
proof can remember abstract register types. The generated table uses
only the compact integer records. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open Cascade.Compile RunLoans
variable {n d L t N : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j) (i : choices n)

private theorem pass {I x y k m I' x' y' k' m' : ℕ}
    (a : {v : Data I x y k m // v.Valid n d L})
    (b : {v : Data I' x' y' k' m' // v.Valid n d L})
    (r : b.val.Represented n d L) (eq : HEq a b) (e : I = I') (f : x = x')
    (g : y = y') (h : k = k') (i : m = m') :
    a.val.Represented n d L := by
  subst_vars
  exact r

private theorem transport {A B : Type} (h : A = B) (v : B) : HEq (h.mpr v) v := by
  subst B
  rfl

theorem underlying (u : Kits hl hd hu g i) :
    (emit hl hd hu g i u).val.Represented n d (scaleCost L) := by
  refine pass (emit hl hd hu g i u) ⟨render hl hd hu g i u,render_valid hl hd hu g i u⟩ (render_seed hl hd hu g i u) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold emit
    refine HEq.trans (transport _ _) ?_
    dsimp only [id]
    exact transport _ _
  all_goals simp only [description,Header.modulus,get_record]

theorem Header.corresponds {hdr : Header n} {ρ : ℝ} (he : hdr.Exact d L ρ)
    (w : ∀ i, hdr.Program i)
    (r : ∀ i, (w i).Represented n d (scaleCost L)) :
    ∃ c : CatalogRow n d (scaleCost L) L ρ,
      page c = hdr.fill (fun i => (w i).compact) := by
  obtain ⟨fit,a,est,c,x,y,k,hm⟩ := he
  unfold Header.fill
  unfold Header.Program at w
  generalize hdr.modulus = m at w r hm ⊢
  subst m
  unfold Data.Represented at r
  choose seed hs using r
  refine ⟨⟨a,est,_,_,_,_,c,x,y,k,fit,seed⟩,?_⟩
  simp only [page,hs]

end ThinMatmul.BudgetTransfer.Flat
