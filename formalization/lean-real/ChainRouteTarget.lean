import MarkDelivered
import MarkDigits
import Adaptive
import ChainRouteObserve

/-! The retained children of a concrete cut, with arbitrary successful
digits and arbitrary outgoing shared-index and monomial coordinates. -/
namespace ThinMatmul.LiveChart.Cut
open PackedBranch (Job Dots Shapes)
open LiveCap (Site)
open ThinMatmul.Dyadic (level)
open ReaderPolicy ReaderPolicy.DyadicBlock
open Adaptive (cfg)
open IntegralAlgebra (E)
open PackedHistory (History execute)
open ChainRows.Prefix.Machine
section
set_option maxHeartbeats 1050000
set_option maxRecDepth 5800
attribute [local csimp] LiveCap.Computed.route_policy RunClock.Config.eq_starts RunClock.Config.eq_origin RunClock.Config.eq_finishWidths
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s m : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls) (c : Code s)

abbrev story := History ((cfg n c.z).batches (itinerary (level n) t.base ls.length) c.c)

abbrev policy := PackedLink.natural
  ((cfg n c.z).policy (itinerary (level n) t.base ls.length) c.state)

abbrev returned (v : t.story c) :=
  (cfg n c.z).finalWidths t.base ls.length (b:=level n)
    (DyadicBlock.radius (by have := u.hn; change 2 ≤ n; omega)) c.state v

structure Child where
  history : t.story c
  word : t.SmallWord
  read : Live.applyProgram (t.schedule c) (raw (D u ls) t.ps word) =
    some (execute (t.policy c) history)
  monomial : Fin s → Fin (2^t.base)
  shared : ∀ z j, Fin (t.returned c history z j)

def parts (m : ℕ) :=
  Residues.split (E m) (level n) ls.reverse (by have := u.hn; omega : 2 ≤ n)
    (DyadicBlock.radius (by have := u.hn; omega)) t.ps

def Delivers (m : ℕ) (g : t.Child c) (x : t.Local) :=
  let z := (t.parts m).get x
  let S := t.make m z.1 c
  (box (D u ls) t.ps x).1 = g.word ∧
    S.Observes g.history ((cfg n c.z).order t.base ls.length c.state g.history)
      (fun j => (g.monomial j).val) (fun b j => (g.shared b j).val) z.2

def getLocal (m : ℕ) (g : t.Child c) : {x : t.Local // t.Delivers c m g x} := by
  let a := cfg n c.z
  have hn : 4 ≤ a.n := by change 4 ≤ n; have := u.hn; omega
  have hr : 2^level n ≤ a.n := DyadicBlock.radius (by have := u.hn; omega)
  have bands : ls.reverse = bandList t.base ls.length := congrArg List.reverse t.ordered
  let keys : {k : Residues.Keys t.ps // Residues.shapes t.ps k =
      a.starts t.base ls.length hn hr c.state t.short g.history g.monomial} :=
    getKeys _ _ _ _ _ _ _ (by simp)
  let k := keys.val
  let letter := getWord (E m) ls.reverse (by have := u.hn; omega : 2 ≤ n) hr t.ps k g.word
  let q := letter.val
  have pass : recover 0 c.held ((clock _).bits q) (t.policy c) 0 = some (execute (t.policy c) g.history) := by
    rw [show (clock _).bits q = _ from letter.property.1]
    exact g.read
  have valid : (t.make m k c).Valid q g.history := by
    obtain ⟨v,hv,eq⟩ := (recover_iff ..).mp pass
    obtain rfl := PackedHistory.execute_injective _ eq
    exact hv
  let location := a.landAt (E m) t.base ls.length hn hr c.state c.held t.short
    g.history g.monomial g.shared ls.reverse _ bands keys.property q valid
  let y := location.val
  refine ⟨(t.parts m).put k y,?_⟩
  unfold Delivers
  rw [(t.parts m).left]
  exact ⟨letter.property.2 y location.property.1,location.property.2⟩

theorem delivery (m : ℕ) (g : t.Child c) : ∃ x : t.Local, t.Delivers c m g x :=
  ⟨_,(t.getLocal c m g).property⟩

theorem unique {g h : t.Child c} {x : t.Local} (one : t.Delivers c m g x)
    (two : t.Delivers c m h x) : g = h := by
  have len : (Dual.make (E m) (level n) ls.reverse (by have := u.hn; omega : 2 ≤ n)
      (DyadicBlock.radius (by have := u.hn; omega))
      (Residues.shapes t.ps ((t.parts m).get x).1)).length = s :=
    (Dual.make_size _ _ _ _ _ _).trans ((Residues.count _ _).trans t.length)
  have same := one.2.same two.2 len
  have label := one.1.symm.trans two.1
  obtain ⟨v,w,r,M,U⟩ := g
  obtain ⟨v',w',r',M',U'⟩ := h
  obtain ⟨eq,mono,shared⟩ := same
  change v = v' at eq
  change w = w' at label
  subst v' w'
  have a : M = M' := funext fun j => Fin.ext (congrFun mono j)
  have b : U = U' := funext fun z => funext fun j =>
    Fin.ext (congrFun (congrFun (shared rfl) z) j)
  subst M' U'
  rfl

def target (m : ℕ) : t.Child c ↪ t.Local where
  toFun g := (t.getLocal c m g).val
  inj' := by
    intro g h eq
    change (t.getLocal c m g).val = (t.getLocal c m h).val at eq
    have a := (t.getLocal c m g).property
    rw [eq] at a
    exact t.unique c a (t.getLocal c m h).property

theorem target_spec (m : ℕ) (g : t.Child c) : t.Delivers c m g (t.target c m g) :=
  (t.getLocal c m g).property

theorem target_word (m : ℕ) (g : t.Child c) :
    (box (D u ls) t.ps (t.target c m g)).1 = g.word :=
  (t.target_spec c m g).1

end
end ThinMatmul.LiveChart.Cut

