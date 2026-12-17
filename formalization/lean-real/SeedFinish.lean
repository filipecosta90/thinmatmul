import LiveStop

/-! With the flow in hand we can inspect its leaf directly. -/
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 850000
namespace ThinMatmul.LiveChart.Front
open PackedBranch PackedBranch.Parallel
open IntegralAlgebra (K)
open PackedHistory (History)
open LiveCap (Site)
open Cut (Piece)
variable {m n d s b I : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {q : Plan s jobs F G} {c : RunClock.Counts}
    {X : Type}

def finalEntry (f : Flow (K hm) s W q V) (e : jobs.map Job.batch = []) (I : ℕ) (X : Type) :
    {e : First I W G ↪ First I V F // ∀ y : First I W G, ∀ h : History (jobs.map Job.batch),
      ∀ A : First I V F ↪ X, f.Simulates I h y.val (address A)
        (Physical.basis (some (A (e y))))} := by
  cases f with
  | @done _ _ _ π perm eq ret =>
    let e := finishRows (I:=I) ret perm eq
    refine ⟨e,?_⟩
    intro y h A
    change Physical.basis (K:=K hm) (some (A (e y))) = Physical.basis (address A (e y).val)
    rw [address_val]
  | fork => contradiction
  | sort => contradiction

namespace Row
open ReaderPolicy.Shared (ranks)
open MultiTensor (delta)
open WindowPower (Reset)
open IntegralAlgebra.VectorBranch (Selected)
open scoped Classical
variable {o : Cut.Order u F₀} {f : Layout u I F₀} {B : Book z o}
    {j : History (jobs₀.map Job.batch)}

def finishing (R : Row hm W G f B j [] c b) (hI : 0 < I) (a : Actions f) :
    {put : Selected 0 j → First I W G ↪ First I u.kept F₀ // R.Done hI a put ∧
      ∀ w y, ∃ x, (R.atRow (R.key w)).put x = put w y} := by
  let fin := fun w => finalEntry (R.node (R.key w)).flow (no_jobs (R.node (R.key w))) I (First I u.kept F₀)
  let put := fun w => (fin w).val.trans (R.atRow (R.key w)).put
  refine ⟨put,?_,fun w y => ⟨(fin w).val y,rfl⟩⟩
  intro w y
  let N := R.node (R.key w)
  let h := finalRank _ (no_jobs N)
  refine ⟨fun p hp => R.prior w ((fin w).val y) p hp (by simp),h,?_,?_⟩
  · exact ranks_convert (no_jobs N) ()
  have eq := (fin w).property y h (R.atRow (R.key w)).put
  have he : Physical.basis (K:=K hm) (some (put w y)) =
      scalar hm (output m hI [] a (put w y)) := by
    funext x
    simp only [Physical.basis,scalar,Function.comp_apply,output,List.reverse_nil,
      List.map_nil,Reset.original,id_eq]
    by_cases e : put w y = x
    · subst x; simp [delta,(IntegralAlgebra.extension hm).h.one]
    simp [delta,e,(IntegralAlgebra.extension hm).h.zero]
  rw [← he]
  exact eq
end Row
end ThinMatmul.LiveChart.Front
