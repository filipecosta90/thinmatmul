import GradeMeterRoots
import PrintParts

/-! Price all short columns of a factored X transform. Nested products
change the copy count for each of the two halves. The tape writes
the right half first. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open ColumnX Layer SpareCopies
open Population (ell)
variable {m n d s t : ℕ} {hm : 0 < m} {l r : List (ColumnX.Axis hm)}

def Priced (x : Writes l n d t) (plan : ℕ → List Form) : Prop :=
  ∀ {B : Type} {b N : ℕ} (e : B ≃ Fin b) (src dst : ColumnX.Address l B n d ↪ Fin N)
    (enough : b*padded n d*volume l ≤ N) (k : Fin N),
    let y := group (radius n) k.val (plan b)
    y.out.map Fraction.read = grades (x B b N e src dst enough).val k ∧
    y.fee ≤ t * price n N.log2

theorem single (a : Decisions l) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : m ≤ 2^SmoothOrders.commonBits n) (q : Good n l) (fit : l.length ≤ d*ell n^2) :
    Priced (leaf l a hn hu small q fit) (fun b => [formIssue l n d b]) := by
  intro B b N e src dst enough k
  have h := issue_cost l a hn hu q fit e src dst enough k
  simp only [leaf,group,List.append_nil,Nat.add_zero,one_mul]
  exact h

theorem groups (h i : ℕ) (a b : List Form) :
    group h i (a++b) = ⟨(group h i a).out ++ (group h i b).out,
      (group h i a).fee + (group h i b).fee⟩ := by
  induction a with
  | nil => simp [group]
  | cons y l ih => simp only [List.cons_append,group,ih,List.append_assoc,Nat.add_assoc]

def combine (l r : List (ColumnX.Axis hm)) (a b : ℕ → List Form) (u : ℕ) :=
  b (u * volume l) ++ a (u * volume r)

theorem priced_pair (dl : Decisions l) (dr : Decisions r) (ql : Good n l) (qr : Good n r)
    (x : Writes l n d s) (y : Writes r n d t) {a b : ℕ → List Form}
    (ax : Priced x a) (by' : Priced y b) :
    Priced (Writes.pair l r dl dr x y ql qr) (combine l r a b) := by
  intro B u N e src dst enough k
  have size : u*padded n d*(volume l*volume r) ≤ N := by
    simpa only [volume,List.map_append,List.prod_append] using enough
  have fitL : u*volume r*padded n d*volume l ≤ N := (le_of_eq (by ac_rfl :
    u*volume r*padded n d*volume l = u*padded n d*(volume l*volume r))).trans size
  have fitR : u*volume l*padded n d*volume r ≤ N := (le_of_eq (by ac_rfl :
    u*volume l*padded n d*volume r = u*padded n d*(volume l*volume r))).trans size
  let left := (e.prodCongr (ordered r dr qr)).trans finProdFinEquiv
  let right := (e.prodCongr (ordered l dl ql)).trans finProdFinEquiv
  have c := by' right (sendRight l r src) (sendRight l r dst) fitR k
  have u' := ax left (sendLeft l r dst) (sendLeft l r dst) fitL k
  simp only [combine,groups,Writes.pair,id]
  rw [List.map_append,c.1,u'.1,seq]
  exact ⟨rfl,(Nat.add_le_add c.2 u'.2).trans (le_of_eq (by rw [Nat.add_mul,Nat.add_comm]))⟩

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
