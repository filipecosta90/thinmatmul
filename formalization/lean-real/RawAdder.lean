import RawMany
import RawCast

/-! Every addition inserts one fresh address. The final lookup in
the encoder is explicit, even for encoders with no additions. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 4400
namespace ThinMatmul.RawPort
open Lean.Grind Transpose GroupedRect Addressed PacketRecovery
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {I J L O T : Type} {p q r z u v : ℕ}
  {A B C : Safe ok I}


def sumCode (K : Type w) : RawCode (Bank.add K) 1 :=
  ⟨[], fun _ => ((),1),fun _ => ((),1),0,rfl,fun _ => rfl,fun _ => rfl,Nat.zero_le _,
    fun _ => le_rfl,fun _ => le_rfl⟩

theorem opt_nil {α : Type} {β : Type w} {x : Option α} (h : x = none)
    (f : x = none → β) (g : ∀ a, x = some a → β) :
    Option.rec (motive:=fun y => x = y → β) f g x rfl = f h := by subst x; rfl
theorem opt_cons {α : Type} {β : Type w} {x : Option α} {v : α} (h : x = some v)
    (f : x = none → β) (g : ∀ a, x = some a → β) :
    Option.rec (motive:=fun y => x = y → β) f g x rfl = g v h := by subst x; rfl

theorem along {α : Type} {β : Type w} {x y : α} (e : y = x) (f : x = y → β) :
    Eq.ndrec (motive:=fun z => x=z → β) f e rfl = f e.symm := by subst y; rfl

def adder {p : ℕ} (A : Safe ok I) {L : Type} (c : Adder J L) (X : (I → K) → L → K)
    (ins : ∀ i, A.Has (fun x => X x i))
    (start : State A p) (input : ∀ i, Read (ins i).val p) (last : Terminal q c) :
    Block A (fun x => c.eval (X x)) (A.adder c X ins) p (4*c.cost+q+1) := by
  match c with
  | .finish f =>
    rw [Safe.adder]
    refine ⟨⟨start.widen (by omega),Carry.widen (stay _) (Nat.zero_le _),rfl⟩,?_⟩
    intro j
    rw [Terminal] at last
    let r : Read (f j) q := last j
    cases e : r.out.1 with
    | none =>
      have h : f j = none := r.hit.symm.trans e
      simp only [opt_nil h,along]
      rw [mpr_val _ _ (by simp [Adder.eval,h])]
      exact (start.zero.spend (r.out.2+1)).widen (q:=p+(4*0+q+1)) (by have := r.fee;omega)
    | some i =>
      have h : f j = some i := r.hit.symm.trans e
      simp only [opt_cons h,along]
      rw [mpr_val _ _ (by simp [Adder.eval,h])]
      exact ((input i).spend (r.out.2+1)).widen (q:=p+(4*0+q+1)) (by have := r.fee;omega)
  | .step i j c =>
    rw [Safe.adder]
    rw [Terminal] at last
    dsimp only
    let c0 := A.call (Bank.add K) (fun x b => if b then X x j else X x i)
      (fun b => by cases b;exact ins i;exact ins j)
      (fun _ _ h => False.elim (List.not_mem_nil h))
    let s := call A (Bank.add K) (fun x b => if b then X x j else X x i)
      (fun b => by cases b;exact ins i;exact ins j)
      (fun _ _ h => False.elim (List.not_mem_nil h)) start (sumCode K)
      (fun b => by cases b;exact input i;exact input j)
    let Z x := Adder.push (X x) (X x i + X x j)
    have combine (hit : ∀ h, c0.dest.Has (fun x => Z x h))
        (h : ∀ i, Read (hit i).val (p+2+2)) :
        Built (c0.dest.adder c Z hit) (p+2+2) (4*c.cost+q+1) ×
        (∀ j, Read ((c0.dest.adder c Z hit).result j).val (p+2+2+(4*c.cost+q+1))) :=
      adder c0.dest c Z hit (s.1.state.widen (by omega)) h last
    have finish (hit : ∀ h, c0.dest.Has (fun x => Z x h))
        (h : ∀ i, Read (hit i).val (p+2+2)) :
        let t := c0.dest.adder c Z hit
        Done A t.dest (Safe.thenKeep c0.saves t.saves) p (4*(1+c.cost)+q+1) ×
        (∀ j, Read (t.result j).val (p+(4*(1+c.cost)+q+1))) := by
      let r := combine hit h
      exact ⟨⟨r.1.state.widen (by omega),Carry.widen (chain s.1.keep r.1.keep) (by omega),s.1.inputs.trans r.1.inputs⟩,
        fun j => (r.2 j).widen (by omega)⟩
    apply finish
    intro h
    cases h with
    | some i => exact (s.1.keep (input i)).widen (by omega)
    | none =>
      dsimp only
      rw [mp_val _ _ (by
        funext x
        change 0 + X x i + X x j = _
        rw [AddCommMonoid.zero_add])]
      exact (s.2 ()).widen (q:=p+2+2) (by omega)
end ThinMatmul.RawPort
