import FiniteLookup
import TraceBudget

/-! Register every finite depth lookup at every level, even for candidate
programs that the rectangular search ultimately rejects. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace ThinMatmul.BudgetTransfer.Flat.Book
open ShortListScale
variable {n C L : ℕ} {ρ : ℝ} (b : Book n)

/-- A scan carries the validity proof for the same row selected by the
original integer ceilings. The scan and its charge use a shared trace. -/
def useRow (b : Book n) (h : b.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q)
    (r : {y : Flat.Entry n // y.Valid (select h.large q hq).val.val C L ρ} × ℕ) :
    Realized n q L ρ (catalogCost L C) × ℕ :=
  (r.1.val.build r.1.property h.large h.time h.reserve h.lo h.hi
    (t:=ScanCost.cutoff q (n^5)) (parameters h.large hq),r.2)

def fetch (h : b.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q) :
    {y : Flat.Entry n // y.Valid (select h.large q hq).val.val C L ρ} × ℕ := by
  let z := Lookup.run b q
  have eq : z.1 = some (b.row (select h.large q hq)) := (Lookup.correct b h.large q hq).1
  have hit : z.1.isSome := by rw [eq]; rfl
  let r := z.1.get hit
  have e : r = b.row (select h.large q hq) := Option.some.inj ((Option.some_get hit).trans eq)
  have ok : r.Valid (select h.large q hq).val.val C L ρ := e.symm ▸ h.rows _
  exact (⟨r,ok⟩,(z.2.map fun i => (i.log2+1)^2).sum)

theorem fetch_eq (h : b.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q) :
    b.fetch h q hq = (⟨b.row (select h.large q hq),h.rows _⟩,Lookup.charge b q) := by
  have eq := (Lookup.correct b h.large q hq).1
  have hit : (Lookup.run b q).1.isSome := by rw [eq]; rfl
  exact Prod.ext (Subtype.ext (Option.some.inj ((Option.some_get hit).trans eq))) rfl

def priced (h : b.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q) :=
  b.useRow h q hq (b.fetch h q hq)

theorem priced_eq (h : b.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q) :
    b.priced h q hq = (b.build h q hq,Lookup.charge b q) := by
  rw [priced,fetch_eq]
  rfl

end ThinMatmul.BudgetTransfer.Flat.Book

namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
variable {n n₁ n₂ C L q N : ℕ}

namespace Station
variable (p : Station n C L)

def priced (q : ℕ) (hq : Φ n ≤ q) :=
  (Flat.flatten p.cat).priced (Flat.flatten_valid p.cat) q hq

theorem priced_eq (q : ℕ) (hq : Φ n ≤ q) :
    p.priced q hq = (p.packed q hq,Flat.Lookup.charge (Flat.flatten p.cat) q) :=
  Flat.Book.priced_eq _ _ _ _

def lookup (q : ℕ) :=
  if Φ n ≤ q then Flat.Lookup.charge (Flat.flatten p.cat) q else 0

theorem fee_eq (q : ℕ) (hq : Φ n ≤ q) : (p.priced q hq).2 = p.lookup q := by
  rw [priced_eq,lookup,ite_eq_left hq]

def ceiling (n N : ℕ) := (10*N + 2*(n^5+1) + 2)*(n^5+N+1)^2

theorem lookup_le (h : 2^q ≤ N) : p.lookup q ≤ ceiling n N := by
  unfold lookup
  split
  · next hq =>
    have less : q < N := Nat.lt_two_pow_self.trans_le h
    have bits := Nat.log2_le_self (n:=max (n^5) q)
    exact (Flat.Lookup.flattened_charge p.cat q hq).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
  · exact Nat.zero_le _

theorem polynomial (n : ℕ) : Poly (fun N => ceiling n (8*N)) := by
  open Poly in
    have h := (constant 8).mul linear
    exact ((((constant 10).mul h).add (constant _)).add (constant 2)).mul
      ((((constant _).add h).add (constant 1)).power 2)

end Station

namespace Triple
variable (p : Triple n n₁ n₂ C L)

def lookup : List Entry → ℕ
  | x::y::z::_ => p.1.lookup x.1 + p.2.1.lookup y.1 + p.2.2.lookup z.1
  | _ => 0

def ceiling (n n₁ n₂ N : ℕ) :=
  Station.ceiling n N + Station.ceiling n₁ N + Station.ceiling n₂ N

theorem lookup_le {xs : List Entry} (hit : xs ∈ trials 3 N) :
    lookup p xs ≤ ceiling n n₁ n₂ (8*N) := by
  obtain ⟨_,_,_,_,_,xs,rfl,h,_,_,_,_,hit,amp⟩ := unroll hit (N:=8*N) le_rfl
  obtain ⟨_,_,_,_,_,xs,rfl,j,_,_,_,_,hit,amp⟩ := unroll hit amp
  obtain ⟨_,_,_,_,_,xs,rfl,k,_,_,_,_,_,_⟩ := unroll hit amp
  exact Nat.add_le_add (Nat.add_le_add (p.1.lookup_le h) (p.2.1.lookup_le j)) (p.2.2.lookup_le k)

end Triple

namespace Machine
variable (M : Machine)

/-- N is the area. The summands include triples whose trials abort at
an earlier station, so this bill also allows eager row selection. -/
def lookupCost (N : ℕ) :=
  (M.table.stations.map fun p => ((trials 3 N).map (Triple.lookup p)).sum).sum

theorem lookup_bound (N : ℕ) : M.lookupCost N ≤
    M.table.stations.length * ((8*N+1)^15 * Triple.ceiling M.n M.mid M.bot (8*N)) := by
  apply sum_bounded
  intro p _
  exact (sum_bounded _ _ (fun _ h => Triple.lookup_le p h)).trans
    (Nat.mul_le_mul_right _ (trials_size 3 N))

theorem lookup_poly : Poly M.lookupCost := by
  have three := ((Station.polynomial M.n).add (Station.polynomial M.mid)).add
    (Station.polynomial M.bot)
  have many := (((Poly.constant 8).mul Poly.linear).add (Poly.constant 1)).power 15
  obtain ⟨k,h⟩ := (Poly.constant M.table.stations.length).mul (many.mul three)
  exact ⟨k,fun N => (M.lookup_bound N).trans (h N)⟩

theorem charged_lookup :
    ∃ k : ℕ, ∀ a b, 0 < a → 0 < b →
    M.recordCost a b + M.lookupCost (a*b) ≤ (a*b+2)^k := by
  obtain ⟨D,h⟩ := M.record_bound
  obtain ⟨k,f⟩ := (M.polynomial D).add M.lookup_poly
  exact ⟨k,fun a b ha hb =>
    (Nat.add_le_add_right (h a b ha hb) (M.lookupCost (a*b))).trans (f _)⟩

end Machine
end ThinMatmul.Cascade.Compile
