import Adaptive
import LivePrice

/-! Each complete band doubles the maximum possible shared axis.
Fresh axes can therefore be installed at exactly the chart cuts. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
variable {k : ℕ} {e : Stamp} {es : List Stamp}
  {a : RunClock.Config} {u : Method (K hm) j}
open ReaderPolicy (TwoMoves choice)
open PackedHistory (History)
open ThinMatmul.Dyadic (Path)

open ZeroTilt (pairs)
open ReaderPolicy.DyadicBlock (itinerary itin_path small_span)
open BlockVariance (parts)
variable {b₀ : ℕ} {l : List ℕ} {c₀ : Bits}

theorem price_bands (i : Fin 3) (ok : Legal c₀ (pairs n l)) :
    price true i c₀ (stamps n l) = price false i c₀ (stamps n l) * 2^l.length := by
  induction l using List.reverseRecOn generalizing c₀ with
  | nil => rfl
  | append_singleton l b ih =>
    have cut : pairs n (l++[b]) = itinerary (level n) b 1 ++ pairs n l := by
      rw [pairs,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.flatMap_cons]
      simp [itinerary,ReaderPolicy.DyadicBlock.bandList,List.range'_succ,pairs];rfl
    rw [cut] at ok
    have h := path_price i (itin_path (level n) b 1) ok.prefix
    rw [pow_succ',← Nat.mul_assoc] at h
    have two := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) h
    have tail := ih ok.suffix
    rw [stamps,cut,List.flatMap_append,price_append,price_append false,steps_length,
      List.length_append,List.length_singleton,two,pow_succ]
    unfold stamps at tail
    rw [tail]
    ac_rfl

def Forecast (n : ℕ) (i : Fin 3) (c : Bits) (w : ℕ) : List (List Stamp) → Prop
  | [] => True
  | rs::ws => w * price true i c rs ≤ n^94 * price false i c rs ∧
      Forecast n i (skip c rs.length) (n^92) ws

theorem forecast_start (hn : 513 ≤ n) (i : Fin 3) (ws : List (List ℕ))
    (size : ∀ l ∈ ws, l.length ≤ ell n)
    (ok : Legal c₀ (ws.flatMap (pairs n))) :
    Forecast n i c₀ (n^92) (ws.map (stamps n)) := by
  induction ws generalizing c₀ with
  | nil => trivial
  | cons l ls ih =>
    rw [List.flatMap_cons] at ok
    rw [List.map_cons, Forecast]
    constructor
    · have span : 2^l.length ≤ n^2 :=
        (small_span (by omega : 4 ≤ n) (size l List.mem_cons_self)).trans
          (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega))
      rw [price_bands i ok.prefix,Nat.mul_comm _ (2^l.length),← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (n^92) span).trans_eq (pow_add n 92 2).symm)
    · rw [show (stamps n l).length = 4*(pairs n l).length from steps_length _]
      exact ih (fun x h => size x (List.mem_cons_of_mem _ h)) ok.suffix

def sheets (n : ℕ) (b : List ℕ) : List (List Stamp) :=
  (parts (ell n) b).reverse.map (stamps n)

theorem pairs_merge (n : ℕ) (ls : List (List ℕ)) :
    ls.reverse.flatMap (pairs n) = pairs n ls.flatten := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,ih,List.flatten_cons]
    simp only [pairs,List.reverse_append,List.flatMap_append]

theorem sheets_flat (n : ℕ) (l : List ℕ) : (sheets n l).flatten = stamps n l := by
  have e := pairs_merge n (parts (ell n) l)
  rw [BlockVariance.parts_flat (Population.ell_pos n)] at e
  unfold sheets stamps
  rw [← List.flatMap_def,← e,List.flatMap_assoc]

theorem sheets_length (n : ℕ) (l : List ℕ) : (sheets n l).length = windows n l := by
  simp [sheets,windows]

def signal (q : Plan s jobs F G) (w : History (jobs.map Job.batch)) (i : Fin s) : Bits :=
  choice 0 (PackedLink.natural q.policy) w i.val

theorem legal_sheet (h : Marked (cfg n z) l q)
    (v : History (jobs.map Job.batch)) (i : Fin s) : Legal (signal q v i) (pairs n l) := by
  obtain ⟨b₀,e,_,_,_,_,clock⟩ := h.clock
  have t : itinerary (level (cfg n z).n) b₀ l.length = pairs n l := by
    conv_rhs => rw [e]
    rfl
  rw [t] at clock
  intro k hk
  let ps := pairs n l
  have eq : ps = ps.take k ++ ps[k]::ps.drop (k+1) :=
    by rw [← List.drop_eq_getElem_cons hk,List.take_append_drop]
  have two := (clock v i _ _ _ eq).1
  rw [List.length_take,Nat.min_eq_left hk.le] at two
  exact two

theorem sheets_start (hn : 513 ≤ n) (h : Marked (cfg n z) l q)
    (v : History (jobs.map Job.batch)) (i : Fin s) (j : Fin 3) :
    Forecast n j (signal q v i) (n^92) (sheets n l) := by
  apply forecast_start hn
  · intro r hr
    exact BlockVariance.parts_short (Population.ell_pos n) _ _ (List.mem_reverse.mp hr)
  rw [pairs_merge,BlockVariance.parts_flat (Population.ell_pos n)]
  exact legal_sheet h v i

end
end ThinMatmul.LiveCap.Inventory
