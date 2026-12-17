import MeshFuel
import MeshEncode
import MeshCheck

/-! Every surviving suffix has bounded dimensions, even if the enclosing
record fails its final comparisons and never becomes a script. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

variable {k B e f i j : ℕ} {s : Size} {u v : Item}
open Splits.Mesh (accept_iff)

def preCap (M k : ℕ) := (M+2)^(6000000*k)

theorem pre_mono (hk : k ≤ i) : preCap M k ≤ preCap M i :=
  Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hk)

theorem pre_small : window M ≤ preCap M (k+1) :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem pre_step {p q : ℕ} (hp : p ≤ preCap M k) (hq : q ≤ preCap M 1) :
    p*q ≤ preCap M (k+1) := by
  unfold preCap at *
  rw [Nat.mul_add,pow_add]
  exact Nat.mul_le_mul hp hq

theorem engine_caps (g : Itinerary s 150001 B n d) (hn : 513≤n) (hd : Φ n ≤ d)
    (per : 2^(n*d) ≤ M) :
    g.num ≤ preCap M 1 ∧ ∀ i, g.width i ≤ preCap M 1 := by
  have lim : resources 150001 n d ≤ preCap M 1 := by
    have pos : 0 < expense d ^ 20 := by unfold expense; positivity
    exact (Nat.le_mul_of_pos_right _ pos).trans (fuel_degree (by decide) hn per)
  have z := Engine.sizes g hn hd
  have y := g.width_pos .y
  have w := g.width_pos .z
  refine ⟨(Nat.le_mul_of_pos_right g.num (Nat.mul_pos y w)).trans (z.1.trans lim),?_⟩
  have first := (Nat.le_mul_of_pos_left _ g.num_pos).trans (z.1.trans lim)
  have second := (Nat.le_mul_of_pos_left _ g.num_pos).trans (z.2.1.trans lim)
  intro i
  cases i
  · exact (Nat.le_mul_of_pos_left _ w).trans second
  · exact (Nat.le_mul_of_pos_right _ w).trans first
  · exact (Nat.le_mul_of_pos_left _ y).trans first

structure Item.Safe (u : Item) (M k : ℕ) : Prop where
  left : u.a ≤ preCap M k
  middle : u.b ≤ preCap M k
  right : u.c ≤ preCap M k
  count : u.plan.length ≤ k
  args : ∀ a ∈ u.plan.args, a ≤ preCap M k

theorem safe_direct (ha : a ≤ window M) (hb : b ≤ window M) (hc : c ≤ window M) :
    Item.Safe ⟨a,b,c,.direct a b c⟩ M (k+1) := by
  have weak : window M ≤ preCap M (k+1) := pre_small
  refine ⟨ha.trans weak,hb.trans weak,hc.trans weak,Nat.succ_le_succ (Nat.zero_le _),?_⟩
  simp only [Script.args,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true]
  exact ⟨ha.trans weak,hb.trans weak,hc.trans weak⟩

theorem safe_lay {t : Token} (h : t.Small (window M)) (old : u.Safe M k)
    (eq : lay u t.a t.b t.c t.i t.j t.k = some v) : v.Safe M (k+1) := by
  unfold lay at eq
  split at eq
  · have e := Option.some.inj eq
    subst v
    obtain ⟨_,a,b,c,i,j,r⟩ := h
    have weak : window M ≤ preCap M (k+1) := pre_small
    have step : preCap M k ≤ preCap M (k+1) := pre_mono (by omega)
    refine ⟨i.trans weak,j.trans weak,r.trans weak,Nat.succ_le_succ old.count,?_⟩
    simp only [Script.args,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,forall_const,and_true]
    exact ⟨⟨i.trans weak,j.trans weak,r.trans weak,a.trans weak,b.trans weak,c.trans weak,
      old.left.trans step,old.middle.trans step,old.right.trans step⟩,
      fun x hx => (old.args x hx).trans step⟩
  contradiction

theorem safe_twist {t : Token} (h : t.Small (window M)) (old : u.Safe M k)
    (eq : twist u t.i t.j t.k = some v) : v.Safe M (k+1) := by
  unfold twist at eq
  split at eq
  · have e := Option.some.inj eq
    subst v
    obtain ⟨_,_,_,_,i,j,r⟩ := h
    have weak : window M ≤ preCap M (k+1) := pre_small
    have step : preCap M k ≤ preCap M (k+1) := pre_mono (by omega)
    refine ⟨i.trans weak,j.trans weak,r.trans weak,Nat.succ_le_succ old.count,?_⟩
    simp only [Script.args,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,forall_const,and_true]
    exact ⟨⟨i.trans weak,j.trans weak,r.trans weak,old.left.trans step,
      old.middle.trans step,old.right.trans step⟩,fun x hx => (old.args x hx).trans step⟩
  contradiction

theorem safe_batch (old : u.Safe M k) (g : Itinerary s 150001 B n d)
    (hn : 513 ≤ n) (hd : Φ n ≤ d) (admissible : Issued g)
    (sane : u.a > 0) (sane' : u.b > 0) (sane'' : u.c > 0)
    (small : n ≤ window M) (small' : d ≤ window M) (per : 2^(n*d) ≤ M) :
    Item.Safe ⟨_,_,_,.batch u.plan sane sane' sane'' g admissible hn hd⟩ M (k+1) := by
  obtain ⟨num,width⟩ := engine_caps g hn hd per
  have weak : window M ≤ preCap M (k+1) := pre_small
  have step : preCap M k ≤ preCap M (k+1) := pre_mono (by omega)
  have one : preCap M 1 ≤ preCap M (k+1) := pre_mono (by omega)
  refine ⟨pre_step old.left (width _),pre_step old.middle (width _),
    pre_step old.right (width _),Nat.succ_le_succ old.count,?_⟩
  simp only [Script.args,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_const,and_true]
  exact ⟨⟨small.trans weak,small'.trans weak,old.left.trans step,old.middle.trans step,
    old.right.trans step,num.trans one,(width _).trans one,(width _).trans one,
    (width _).trans one,per.trans ((extras M).2.trans weak)⟩,
    fun x hx => (old.args x hx).trans step⟩

theorem safe_stack {t : Token} (h : t.Small (window M)) (old : u.Safe M k)
    (eq : stack M u t.a t.b t.c t.i t.j = some v) : v.Safe M (k+1) := by
  unfold stack at eq
  split at eq
  · rename_i ok
    have e := Option.some.inj eq
    subst v
    exact safe_batch old _ _ _ _ _ _ _ h.2.2.2.2.1 h.2.2.2.2.2.1 ok.2.2.2.1
  contradiction

theorem safe_parse {l : List Token} (h : ∀ t ∈ l, t.Small (window M))
    (eq : parse M l = some v) : v.Safe M l.length := by
  induction l generalizing v with
  | nil => contradiction
  | cons t l ih =>
    have ok := h _ List.mem_cons_self
    have old := fun {u : Item} => @ih u (fun z h' => h z (List.mem_cons_of_mem _ h'))
    rw [parse] at eq
    split at eq
    · have e := Option.some.inj eq
      subst v
      exact safe_direct ok.2.1 ok.2.2.1 ok.2.2.2.1
    · obtain ⟨p,hp,r⟩ := Option.bind_eq_some_iff.mp eq
      exact safe_lay ok (old hp) r
    · obtain ⟨p,hp,r⟩ := Option.bind_eq_some_iff.mp eq
      exact safe_stack ok (old hp) r
    · obtain ⟨p,hp,r⟩ := Option.bind_eq_some_iff.mp eq
      exact safe_twist ok (old hp) r
    contradiction

end ThinMatmul.Aspect.Mesh
