import RootJob
import SliceAction

/-! One sparse program on a fixed array for all initial Fourier roots. -/
namespace ThinMatmul.IntegralAlgebra.Initial
open SmoothOrders (needed lengthAt Reserved reservation)
open Population (ell r)
open SingleRun.Spare (reserved)
open WindowPower IntegralLayers
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d p H : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

def unused {s : ℕ} (a : List (Fin s)) :
    {i : Fin s // i ∉ a} ≃ Fin (Fintype.card {i : Fin s // i ∉ a}) :=
  let l := (List.finRange s).filter (fun i => decide (i ∉ a))
  let e : {i : Fin s // i ∉ a} ≃ Fin l.length :=
    { toFun := fun x => ⟨l.idxOf x.val,List.idxOf_lt_length_of_mem (by simp [l,x.property])⟩
      invFun := fun j => ⟨l.get j,by
        have h := List.get_mem l j
        exact of_decide_eq_true (List.mem_filter.mp h).2⟩
      left_inv := fun x => Subtype.ext (List.getElem_idxOf _)
      right_inv := fun j => Fin.ext (List.get_idxOf ((List.nodup_finRange s).filter _) j) }
  e.trans (finCongr ((Fintype.card_congr e).trans (Fintype.card_fin _)).symm)

def orderSlice {a : List (Fin (2*d))} (nd : a.Nodup) :
    Address n d (2*d) ≃ Slice n d a.length :=
  let e : RootSlices.Outside (reservation n (2^n)) a ≃ Fin (idle n d a.length) :=
    let E := (Equiv.arrowCongr (unused a) (Equiv.refl (Fin (reservation n (2^n))))).trans
      finFunctionFinEquiv
    E.trans (finCongr (by
      rw [← Fintype.card_fin ((reservation n (2^n))^(Fintype.card {i : Fin (2*d) // i ∉ a})),
        ← Fintype.card_congr E]
      exact RootSlices.outside_card nd _))
  { toFun := fun z => (e (RootSlices.outside a z.2),z.1,RootSlices.restrict a z.2)
    invFun := fun z => (z.2.1,RootSlices.merge a z.2.2 (e.symm z.1))
    left_inv := by
      intro z
      simp only [Equiv.symm_apply_apply,RootSlices.merge_restrict]
    right_inv := by
      intro z
      simp only [RootSlices.outside_merge,RootSlices.restrict_merge nd,Equiv.apply_symm_apply] }

variable (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
include hn hd in
theorem disjoint {a : List (Fin (2*d))} (ha : a ∈ pieces n d) : a.Nodup := by
  have nd := List.nodup_finRange (2*d)
  rw [← flat hn hd] at nd
  obtain ⟨l,r,h⟩ := List.mem_iff_append.mp ha
  rw [h,List.flatten_append,List.flatten_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

def stage (hn : 513 ≤ n) (hu : d ≤ n^5) (a : List (Fin (2*d))) :
    Graded R.1 n d 7 (width n) (Schedule.fin (countSlots n d)) :=
  if ok : a.Nodup ∧ a.length*(n+1) ≤ d*ell n^2 then
    job R hn hu ok.2 (RootSlices.short ok.1) (orderSlice ok.1)
  else Graded.empty ..

include hd in
theorem stage_action {a : List (Fin (2*d))} (ha : a ∈ pieces n d) (v : Place n d → K R.1) :
    Layer.run (raw (stage R hn hu a).fs) v ∘ (visible n d).put =
      RootSlices.lift a (partAction R d a) (v ∘ (visible n d).put) := by
  have fit := short hn hd a ha
  have nd := disjoint hn hd ha
  funext i
  simp only [Function.comp_apply,stage,dite_eq_left (And.intro nd fit)]
  rw [job_run]
  simp only [partAction,dite_eq_left fit,RootSlices.lift,orderSlice,Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk,Equiv.symm_apply_apply]
  rfl

def initialProgram (hn : 513 ≤ n) (hu : d ≤ n^5) :=
  Graded.chain ((pieces n d).map (stage R hn hu))

include hd in
theorem all_parts (l : List (List (Fin (2*d)))) (sub : ∀ a ∈ l, a ∈ pieces n d)
    (v : Place n d → K R.1) :
    Layer.run (raw (Graded.chain (l.map (stage R hn hu))).fs) v ∘ (visible n d).put =
      RootSlices.run (partAction R d) l (v ∘ (visible n d).put) := by
  rw [Graded.chain_eval]
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.foldl_cons,ih (fun z hz => sub z (List.mem_cons_of_mem _ hz)),
      stage_action R hn hd hu (sub a List.mem_cons_self)]
    rfl

variable (G : MultiState.Config (2*d)) (side : ∀ i, (G.factors i).output = .x)

include hd side in
theorem initial_run (i j : Fin (reserved n d)) (x w : Fin (2*d) → Fin (reservation n (2^n)))
    (z : K R.1) (v : Place n d → K R.1)
    (loaded : v ∘ (visible n d).put = RootSlices.point i x z) :
    Layer.run (raw (initialProgram R hn hu).fs) v ((visible n d).put (j,w)) =
      z * (MultiTensor.delta i j * PackedFourier.linear G (fun _ => rootTransform R)
        .x (Fin.val ∘ x) (Fin.val ∘ w)) := by
  have h := all_parts R hn hd hu (pieces n d) (fun _ e => e) v
  rw [loaded] at h
  exact (congrFun h (j,w)).trans (run_parts R G side hn hd i j x w z)

include hd in
theorem measures :
    let f := initialProgram R hn hu
    f.fs.length = ((pieces n d).map (fun a => (execute R a.length).length)).sum +
      2*(pieces n d).length ∧
    exponent f.fs = ((pieces n d).map (fun a => exponent (execute R a.length))).sum ∧
    budget f.bs = (9*ell n+2)*(pieces n d).length := by
  dsimp only [initialProgram]
  obtain ⟨len,exp,bd⟩ := Graded.sums ((pieces n d).map (stage R hn hu))
  rw [len,exp,bd]
  simp only [List.map_map,Function.comp_def]
  suffices ∀ l : List (List (Fin (2*d))), (∀ a ∈ l, a ∈ pieces n d) →
      (l.map (fun a => (stage R hn hu a).fs.length)).sum =
        (l.map (fun a => (execute R a.length).length)).sum + 2*l.length ∧
      (l.map (fun a => exponent (stage R hn hu a).fs)).sum =
        (l.map (fun a => exponent (execute R a.length))).sum ∧
      (l.map (fun a => budget (stage R hn hu a).bs)).sum = (9*ell n+2)*l.length from
    this _ (fun _ h => h)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro sub
    obtain ⟨x,y,z⟩ := ih (fun b hb => sub b (List.mem_cons_of_mem _ hb))
    have ha := sub a List.mem_cons_self
    have nd := disjoint hn hd ha
    have fit := short hn hd a ha
    obtain ⟨sz,ex,wt⟩ := job_size R fit (RootSlices.short nd) hn hu (orderSlice nd)
    simp only [List.map_cons,List.sum_cons,List.length_cons,x,y,z]
    rw [stage,dite_eq_left (And.intro nd fit),sz,ex,wt,Nat.mul_succ 2 l.length,Nat.mul_succ (9*ell n+2) l.length]
    omega


open BudgetTransfer (bitCap)
open SmoothOrders (maxBits)

theorem initial_bounds {C M : ℕ} (a : SingleRun.Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hc : 110 ≤ C)
    {w : needed n a.lists → ℕ}
    (spec : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w) :
    let f := initialProgram spec hn hu
    width n ≤ n^C ∧ f.fs.length ≤ n^C ∧ budget f.bs*ell n ≤ C*n ∧
    exponent f.fs ≤ bitCap n C ∧ f.Small (bitCap n C) := by
  obtain ⟨fan,_,_,ex,edge⟩ := limits a hn hm hd hu (show 90 ≤ C by omega) spec
  obtain ⟨len,exp,bd⟩ := measures spec hn hd hu
  obtain ⟨_,dep,_⟩ := dimensions spec hn hd hu
  have count' := count hn hd
  have pos := Population.ell_pos n
  have low : (pieces n d).length * ell n ≤ 10*n :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans count'
  have few : (pieces n d).length ≤ 10*n :=
    (Nat.le_mul_of_pos_right _ pos).trans low
  refine ⟨fan,?_,?_,exp.trans_le ex,?_⟩
  · rw [len]
    have up : n^8 ≤ n^C := Nat.pow_le_pow_right (by omega) (by omega)
    have big : 20*n ≤ n^7 := by
      rw [show (7:ℕ) = 1+6 from rfl,pow_add,pow_one,mul_comm]
      exact Nat.mul_le_mul_left n ((show 20 ≤ n by omega).trans (Nat.le_self_pow (by decide : (6:ℕ) ≠ 0) n))
    refine le_trans ?_ up
    have mul : 2*n^7 ≤ n^8 := by
      rw [pow_succ n 7,mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [bd]
    calc
      _ = 9*((pieces n d).length*ell n^2)+2*((pieces n d).length*ell n) := by ring
      _ ≤ 110*n := by omega
      _ ≤ C*n := Nat.mul_le_mul_right _ hc
  · apply Graded.chain_small
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    have nd := disjoint hn hd hb
    have fit := short hn hd b hb
    rw [stage,dite_eq_left (And.intro nd fit)]
    exact job_small spec fit (RootSlices.short nd) hn hu (orderSlice nd) _ (edge b hb)

end
end ThinMatmul.IntegralAlgebra.Initial

