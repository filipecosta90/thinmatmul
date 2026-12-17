import MeshScanSizes

/-! Bound the actual registers at each loan, including those used on
a recipe that will eventually fail a dimension comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}


namespace Counters
open SmoothOrders (Reserved needed lengthAt commonBits)
open IntegralAlgebra
open PackedBranch (config batches Shapes Dots)
open PackedFourier (terminal initial played carry)
open GroupSize (Positive Regular)
open MultiTensor (Restriction)
open MultiState (Config)
open Loan (trace roll pay)
open SingleRun (Lists admissible run issued)
noncomputable section

structure Fits (R I : ℕ) (V : Dots) : Prop where
  copies : 0<I ∧ I≤R
  side : ∀ i, 0<V i ∧ V i≤R

def Safe (n R : ℕ) : List Loan → ℕ → Dots → Prop
  | [], I, V => Fits R I V
  | t::ts, I, V => Fits R I V ∧ Safe n R ts (issued n I (batches t.blocks)) (pay n V t)

variable {m R D s I x y k H p : ℕ} {F G : Shapes s} {ts : List Loan}
  {gs : Lists} {w : needed n gs → ℕ}

private theorem smaller (J U V : ℕ) (f : Fin s → ℕ) (hj : 0<J) (hu : 0<U) (hv : 0<V)
    (hp : ∀ i, 0 < f i) (h : (MultiState.schedule J U V f).length ≤ R) :
    J ≤ R ∧ U ≤ R ∧ V ≤ R := by
  simp only [MultiState.schedule,PackedDigit.cross_length,List.length_finRange] at h
  have e := List.length_pos_of_mem ((BatchRestriction.axes_mem f (fun _ => 0)).mpr hp)
  have b := Nat.mul_pos hv e
  have a := Nat.mul_pos hu b
  have z := (Nat.le_mul_of_pos_left _ hj).trans h
  exact ⟨(Nat.le_mul_of_pos_right _ a).trans h,
    (Nat.le_mul_of_pos_right _ b).trans z,
    (Nat.le_mul_of_pos_right _ e).trans ((Nat.le_mul_of_pos_left _ hu).trans z)⟩

def Dimensions (R : ℕ) (C : Config s) :=
  (GroupSize.xs C).length ≤ R ∧ (GroupSize.ys C).length ≤ R

theorem bounds {J : ℕ} {V : Dots} (h : Dimensions R (config J V F))
    (pos : Positive (config J V F)) : Fits R J V := by
  have a := smaller _ _ _ _ pos.copies pos.xy pos.zx (fun i => (pos.live i).1) h.1
  have b := smaller _ _ _ _ pos.copies pos.yz pos.xy (fun i => (pos.live i).2.1) h.2
  refine ⟨⟨pos.copies,a.1⟩,?_⟩
  intro i
  fin_cases i
  · exact ⟨pos.yz,b.2.1⟩
  · exact ⟨pos.zx,a.2.2⟩
  · exact ⟨pos.xy,a.2.1⟩

theorem path (hn : 513 ≤ n) (res : Reserved n H (lengthAt n gs) p m w)
    (good : ∀ l ∈ gs, admissible n l)
    (hi : 0<I) (hx : 0<x) (hy : 0<y) (hk : 0<k)
    (f : Route s n ts F G) (reg : Regular F)
    (mem : ∀ l ∈ trace ts, l ∈ gs) (J : ℕ) (V : Dots)
    (post : Restriction ((config (run n J (trace ts)) (roll n V ts) G).tensor (K res.1))
      (OuterBlocks.simultaneous (K res.1) I x y k))
    (initial : Dimensions R (config J V F)) : Safe n R ts J V := by
  classical
  induction f generalizing J V with
  | done => exact bounds initial (GroupSize.positive post (BudgetTransfer.Packed.nonzero res.1) hi hx hy hk)
  | @step a b bs U W L ts T π E g tail ih =>
    let t := Loan.mk a bs L
    let j := issued n J (batches bs)
    let u := pay n V t
    have np : 0 < n := by omega
    have hl := mem (batches bs) List.mem_cons_self
    let h := played g J (Nat.pow_pos np) (good _ hl) (padded_group res _ hl)
    let a₀ := carry π E V h
    have mem' : ∀ l ∈ trace ts, l ∈ gs := fun l h => mem l (List.mem_cons_of_mem _ h)
    let b₀ := tail.play np (fun l h => good l (mem' l h))
      (fun l h => padded_group res l (mem' l h)) j u
    let after := b₀.thenDo post
    have r₀ := (GroupSize.joined ..).mp reg
    have reg' : Regular (π.join W E) := (GroupSize.joined ..).mpr ⟨r₀.1.group g,r₀.2⟩
    have unit := BudgetTransfer.Packed.nonzero res.1
    have p₀ := GroupSize.positive after unit hi hx hy hk
    have limits := GroupSize.sizes a₀ unit reg' p₀
    have p := GroupSize.positive (a₀.thenDo after) unit hi hx hy hk
    exact ⟨bounds initial p,ih reg' mem' j u post
      ⟨limits.1.trans initial.1,limits.2.1.trans initial.2⟩⟩

variable {C A : ℕ} {shape : Size}
theorem itinerary (u : Itinerary shape C A n d) (hn : 513≤n) :
    Safe n (resources C n d) u.ts (seed C n d) (capital C d) := by
  classical
  let R := (Engine.orders hn u.brief).1 (SmoothOrders.Select.binary n)
  let O := config (seed C n d) (capital C d) u.F
  let D := config u.num (roll n (capital C d) u.ts) u.G
  let post : Restriction (D.tensor (K R.1)) (OuterBlocks.simultaneous (K R.1) u.num
      (u.width .y) (u.width .z) (u.width .x)) :=
    terminal D le_rfl le_rfl le_rfl le_rfl u.live
  let journey := u.route.play (by omega) u.admissible (padded_group R) (seed C n d) (capital C d)
  have unit := BudgetTransfer.Packed.nonzero R.1
  have pos : GroupSize.Positive O :=
    GroupSize.positive (journey.thenDo post) unit u.num_pos (u.width_pos .y) (u.width_pos .z) (u.width_pos .x)
  have fit : ∀ i, (O.factors i).need ≤ (root R).n := fun i => (u.cap i).trans (root_le R)
  let T := initial O (fun _ => root R) fit
  have terms : T.terms = resources C n d := by
    rw [show T.terms = _ from PackedFourier.initial_terms O (fun _ => root R) fit]
    change seed C n d * 2^(C*d) * 2^(C*d) * 2^(C*d) * (Scale.capacity n)^(2*d) =
      seed C n d * (2^(C*d))^3 * (Scale.capacity n)^(2*d)
    ring
  have le := GroupSize.sizes T.formula unit u.regular pos
  exact path hn R u.admissible u.num_pos (u.width_pos .y) (u.width_pos .z) (u.width_pos .x)
    u.route u.regular (fun _ h => h) (seed C n d) (capital C d) post
    ⟨le.1.trans terms.le,le.2.1.trans terms.le⟩

end
end Counters

end ThinMatmul.Aspect.Mesh
