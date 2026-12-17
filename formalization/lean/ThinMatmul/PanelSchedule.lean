import ThinMatmul.PanelFastCost
import ThinMatmul.FirstForms

/-!
A concrete schedule for equation (1). The wires grouped at one matrix
are written in order into width-v panels, padding the last with zeros.
An answer is read by its position within its bucket. Equal requests may
share an answer; every occurrence is counted in the upper bound.
-/
namespace ThinMatmul.PowerFormula
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.ScanCost
open ThinMatmul.Transpose (Network)
universe u
variable {K : Type u} {A Q : Type} {n v : Nat}

/-- Evaluate a list of outputs once, then read the stored values.
Only reads, wiring and routing are free. Duplicate keys are charged
for every occurrence. -/
def tabulate {V : Type u} [DecidableEq A] (l : List A) (z : V) (f : A → V) :=
  let values := l.map (fun a => (a,f a))
  fun a => lookup a z values

theorem tabulate_mem {V : Type u} [DecidableEq A] (l : List A) (z : V) (f : A → V)
    (a : A) (h : a ∈ l) : tabulate l z f a = f a := lookup_map _ _ _ h

def tabFin {V : Type u} (z : V) (f : Fin n → V) := tabulate (List.finRange n) z f

theorem tabFin_eq {V : Type u} (z : V) (f : Fin n → V) : tabFin z f = f :=
  funext fun a => tabulate_mem _ _ _ a (List.mem_finRange _)

namespace Group
variable [DecidableEq A] (key : Q → A) (qs : List Q)

def bucket (a : A) := qs.filter fun q => decide (key q = a)

def slots (pool : List A) :=
  (pool.map (fun a => (bucket key qs a).length)).sum

theorem slots_cons (q : Q) (pool : List A) :
    slots key (q::qs) pool =
    slots key qs pool + pool.countP (fun a => decide (key q = a)) := by
  unfold slots bucket
  induction pool with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.countP_cons, ih, List.filter_cons]
    split <;> simp_all <;> omega

theorem at_most_one (a : A) (pool : List A) (nd : pool.Nodup) :
    pool.countP (fun k => decide (a = k)) ≤ 1 := by
  induction pool with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons]
    by_cases eq : a = b
    · subst b
      have h : l.filter (fun k => decide (a = k)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro k hk
        obtain ⟨hm,he⟩ := List.mem_filter.mp hk
        exact hn ((_root_.of_decide_eq_true he).symm ▸ hm)
      rw [List.countP_eq_length_filter, h]
      simp
    · simpa [eq] using ih hd

theorem slots_le (pool : List A) (hd : pool.Nodup) :
    slots key qs pool ≤ qs.length := by
  induction qs with
  | nil => simp [slots, bucket, List.map_const', List.sum_replicate_nat]
  | cons q tail ih =>
    rw [slots_cons, List.length_cons]
    exact Nat.add_le_add ih (at_most_one _ _ hd)

def panels (pool : List A) (v : Nat) :=
  pool.flatMap fun a => (List.range (cutoff (bucket key qs a).length v)).map (a, ·)

theorem bound (pool : List A) (v : Nat) :
    (panels key qs pool v).length * v ≤ pool.length * v + slots key qs pool := by
  unfold panels slots
  induction pool with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.succ_mul]
    have h := Nat.div_mul_le_self ((bucket key qs a).length + v - 1) v
    unfold cutoff at *
    omega

theorem grouping (pool : List A) (hd : pool.Nodup) (v : Nat) :
    (panels key qs pool v).length * v ≤ pool.length * v + qs.length :=
  Nat.le_trans (bound key qs pool v) (Nat.add_le_add_left (slots_le key qs pool hd) _)

variable [DecidableEq Q]

def slot (hv : 0 < v) (q : Q) : Fin v :=
  ⟨(bucket key qs (key q)).idxOf q % v, Nat.mod_lt _ hv⟩

def address (v : Nat) (q : Q) :=
  (key q, (bucket key qs (key q)).idxOf q / v)

omit [DecidableEq Q] in
theorem in_bucket (q : Q) (hq : q ∈ qs) : q ∈ bucket key qs (key q) := by
  simp [bucket, hq]

theorem address_mem (hv : 0 < v) (pool : List A) (q : Q) (hq : q ∈ qs)
    (hk : key q ∈ pool) : address key qs v q ∈ panels key qs pool v := by
  refine List.mem_flatMap.mpr ⟨key q, hk, List.mem_map.mpr ⟨_, List.mem_range.mpr ?_, rfl⟩⟩
  apply (Nat.div_lt_iff_lt_mul hv).mpr
  exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (in_bucket key qs q hq))
    ((cutoff_le_iff hv).mp (Nat.le_refl _))

def pack [Zero K] (Y : Q → Fin n → K) (p : A × Nat) (j : Fin n) (k : Fin v) :=
  let l := bucket key qs p.1
  if h : p.2 * v + k.val < l.length then Y l[p.2 * v + k.val] j else 0

theorem read_pack [Zero K] (hv : 0 < v) (q : Q) (hq : q ∈ qs) (Y : Q → Fin n → K)
    (j : Fin n) : pack key qs Y (address key qs v q) j (slot key qs hv q) = Y q j := by
  have hin := List.idxOf_lt_length_iff.mpr (in_bucket key qs q hq)
  simp only [pack, address, slot, Nat.div_add_mod', dite_eq_left hin, List.getElem_idxOf]

end Group

/-- Three shared linear networks separated by one layer of products.
The left network's output schedule enumerates all product gates. -/
structure NetworkPanel (K : Type u) (n v : Nat) where
  Wire : Type
  wireEq : DecidableEq Wire
  left : Network K (Fin n × Fin n) Wire
  right : Network K (Fin n × Fin v) Wire
  decode : Network K Wire (Fin n × Fin v)

namespace NetworkPanel
variable (P : NetworkPanel K n v)
def products := P.left.outputs.size

def work := P.left.cost + P.right.cost + P.products + P.decode.cost

variable [CommRing K]

def eval (X : Fin n → Fin n → K) (Y : Fin n → Fin v → K) (i : Fin n) (k : Fin v) :=
  letI := P.wireEq
  let left := P.left.eval (fun ij => X ij.1 ij.2)
  let right := P.right.eval (fun jk => Y jk.1 jk.2)
  let products := P.left.outputs.entries.map fun t => (t, left t * right t)
  P.decode.eval (fun t => lookup t 0 products) (i,k)

end NetworkPanel

/-- In rank mode the panel's internal additions are outside the
accounting. Every other scalar operation is still counted. In work
mode the complete cost of each panel is included. -/
inductive Mode where
  | rank
  | work

inductive Kernel (K : Type u) [CommRing K] (n v : Nat) : Mode → Type (u+1) where
  | circuit (p : NetworkPanel K n v) : Kernel K n v .work
  | shared (p : Panel.Plan n n v) (f : Panel.Fast K p) (valid : f.Valid) : Kernel K n v .work
  | panel (p : Panel.Plan n n v) : Kernel K n v .rank

namespace Kernel
variable [CommRing K] {mode : Mode} (P : Kernel K n v mode)

def products := match P with
  | .shared p _ _ => p.products
  | .circuit p => p.products
  | .panel p => p.products

def work := match P with
  | .shared _ f _ => f.work
  | .circuit p => p.work
  | .panel p => p.products

def eval (X : Fin n → Fin n → K) (Y : Fin n → Fin v → K) :=
  match P with
  | .shared _ f _ => f.eval X Y
  | .circuit p => p.eval X Y
  | .panel p => p.eval X Y

def Correct := ∀ X Y i k, P.eval X Y i k =
  sumOn (List.finRange n) (fun j => X i j * Y j k)

variable [DecidableEq A] [DecidableEq Q] (key : Q → A) (qs : List Q)
  (pool : List A) (hv : 0 < v)
  (X : A → Fin n → Fin n → K) (Y : Q → Fin n → K)

open Group
def dispatch :=
  let table := tabulate (panels key qs pool v) (fun _ _ => 0) (fun p =>
    let out := P.eval (X p.1) (pack key qs Y p)
    tabFin (fun _ => 0) (fun i => tabFin 0 (out i)))
  fun q i => table (address key qs v q) i (slot key qs hv q)

theorem dispatch_correct (hP : P.Correct) (q : Q) (hq : q ∈ qs) (hk : key q ∈ pool)
    (i : Fin n) :
    P.dispatch key qs pool hv X Y q i =
      sumOn (List.finRange n) (fun j => X (key q) i j * Y q j) := by
  unfold dispatch
  simp only [tabFin_eq]
  rw [tabulate_mem _ _ _ _ (address_mem key qs hv pool q hq hk), hP]
  apply congrArg (sumOn _)
  funext j
  rw [read_pack key qs hv q hq Y j]
  rfl
end Kernel
end ThinMatmul.PowerFormula
