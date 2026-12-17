import WindowEncodeRows
import WindowTrim

/-! Lossless storage of the entire payload. The ten scalar fields are
decoded first. The dependent dimensions then determine every finite
alphabet, the three sparse row types and all table lengths. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2700000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Writing
open Writer SmoothOrders GroupedRect.Combine
variable {I x y k m n C d M : ℕ}

structure Fields where
  j : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  r : ℕ
  P : ℕ
  Q : ℕ
  B : ℕ
  D : ℕ
  exponent : ℕ

def fields (a : Data I x y k m) : Fields :=
  ⟨a.j,a.s,a.u,a.v,a.r,a.P,a.Q,a.B,a.D,a.exponent⟩

def fieldsFee (M : ℕ) :=
  let a := width M
  a+(a+(a+(a+(a+(a+(a+(a+(a+a))))))))

def header (M : ℕ) : Writer Fields (fieldsFee M) :=
  let a := variableNat M
  (a.pair (a.pair (a.pair (a.pair (a.pair (a.pair (a.pair (a.pair (a.pair a))))))))).via
    (fun b => (b.j,b.s,b.u,b.v,b.r,b.P,b.Q,b.B,b.D,b.exponent))
    (fun ⟨j,s,u,v,r,p,q,b,d,e⟩ => some ⟨j,s,u,v,r,p,q,b,d,e⟩)

abbrev Tables (I x y k m : ℕ) (h : Fields) :=
  Table h.j (Fin h.s) × Table h.s (Option (Fin h.j)) ×
  Code m h.s h.P × Code m h.u h.Q × Code m h.v h.B ×
  Table h.j (Option (Fin I × Fin x × Fin y)) ×
  Table (blocks I y k).size (Fin h.u) × Table (blocks I x k).size (Fin h.v) ×
  Table h.r (Fin h.s × Fin h.u × Fin h.v) × List (Mask h.s)

def tablesFee (M : ℕ) :=
  let z := width M
  let f := repeatFee M z
  let p := repeatFee M (z+(z+z))
  let a := sparseFee M
  f+(repeatFee M (z+1)+(a+(a+(a+(repeatFee M (z+(z+z)+1)+(f+(f+(p+
    repeatFee M (maskFee M)))))))))

def triple (u v w M : ℕ) : Writer (Fin u × Fin v × Fin w)
    (width M + (width M + width M)) :=
  (bounded u M).pair ((bounded v M).pair (bounded w M))

def tables (I x y k m M : ℕ) (h : Fields) : Writer (Tables I x y k m h) (tablesFee M) :=
  ((bounded h.s M).tabular h.j M).pair (
  ((bounded h.j M).optional.tabular h.s M).pair (
  (sparse m h.s h.P M).pair (
  (sparse m h.u h.Q M).pair (
  (sparse m h.v h.B M).pair (
  ((triple I x y M).optional.tabular h.j M).pair (
  ((bounded h.u M).tabular (blocks I y k).size M).pair (
  ((bounded h.v M).tabular (blocks I x k).size M).pair (
  ((triple h.s h.u h.v M).tabular h.r M).pair ((mask h.s M).many M)))))))))

def split (a : Data I x y k m) : Σ h, Tables I x y k m h :=
  ⟨fields a,a.place,a.fromSlot,a.first,a.right,a.output,a.keys,a.ys,a.zs,a.target,a.tests⟩

def merge (v : Σ h, Tables I x y k m h) : Option (Data I x y k m) :=
  let ⟨h,place,fromSlot,first,right,output,keys,ys,zs,target,tests⟩ := v
  if ok : ∀ j i, fromSlot.read j = some i ↔ place.read i = j then
    some ⟨h.j,h.s,h.u,h.v,h.r,h.P,h.Q,h.B,h.D,h.exponent,
      place,fromSlot,ok,first,right,output,keys,ys,zs,target,tests⟩
  else none

def limit (M : ℕ) := fieldsFee M + tablesFee M

def file (I x y k m M : ℕ) : Writer (Data I x y k m) (limit M) :=
  ((header M).dependent (tables I x y k m M)).via split merge

theorem merge_split (a : Data I x y k m) : merge (split a) = some a := by
  simp only [merge,split,fields]
  erw [dite_eq_left a.agreement]

structure Ready (a : Data I x y k m) (M : ℕ) : Prop where
  j : a.j ≤ M
  s : a.s ≤ M
  u : a.u ≤ M
  v : a.v ≤ M
  r : a.r ≤ M
  P : a.P ≤ M
  Q : a.Q ≤ M
  B : a.B ≤ M
  D : a.D ≤ M*M+M+2
  exponent : a.exponent ≤ M
  X : a.first.length ≤ M
  Y : a.right.length ≤ M
  Z : a.output.length ≤ M
  Ibound : I ≤ M
  xbound : x ≤ M
  ybound : y ≤ M
  ys : (blocks I y k).size ≤ M
  zs : (blocks I x k).size ≤ M
  tests : a.tests.length ≤ M
  masks : ∀ b ∈ a.tests, Bounded b M
  dim : Fourier.rank (orders m) ≤ M
  bits : ∀ z ∈ a.payload, z.natAbs ≤ 2^(M*M+M)

variable {a : Data I x y k m}
theorem header_ok (h : Ready a M) : (header M).Good (fields a) := by
  dsimp only [header]
  apply via_ok
  · have cap : M ≤ M*M+M+2 := by omega
    exact pair_ok (nat_ok (M:=M) _ (h.j.trans cap))
      (pair_ok (nat_ok (M:=M) _ (h.s.trans cap))
      (pair_ok (nat_ok (M:=M) _ (h.u.trans cap))
      (pair_ok (nat_ok (M:=M) _ (h.v.trans cap))
      (pair_ok (nat_ok (M:=M) _ (h.r.trans cap))
      (pair_ok (nat_ok (M:=M) _ (h.P.trans cap))
      (pair_ok (nat_ok (M:=M) _ (h.Q.trans cap))
      (pair_ok (nat_ok (M:=M) _ (h.B.trans cap))
      (pair_ok (nat_ok (M:=M) _ h.D) (nat_ok (M:=M) _ (h.exponent.trans cap))))))))))
  rfl

theorem triple_ok {u v w : ℕ} (z : Fin u × Fin v × Fin w) (a : u ≤ M)
    (b : v ≤ M) (c : w ≤ M) : (triple u v w M).Good z :=
  pair_ok (bounded_ok z.1 a) (pair_ok (bounded_ok z.2.1 b) (bounded_ok z.2.2 c))

theorem tables_ok (h : Ready a M) :
    (tables I x y k m M (fields a)).Good (split a).2 := by
  have x1 := sparse_ok (m:=m) a.first h.X h.s h.dim h.P (fun z hz =>
    h.bits z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz))))
  have y1 := sparse_ok (m:=m) a.right h.Y h.u h.dim h.Q (fun z hz =>
    h.bits z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))))
  have z1 := sparse_ok (m:=m) a.output h.Z h.v h.dim h.B (fun z hz =>
    h.bits z (List.mem_append_left _ (List.mem_append_right _ hz)))
  have t1 := masks_ok a.tests h.tests h.s h.masks
    (fun z hz => h.bits z (List.mem_append_right _ hz))
  exact pair_ok (table_ok _ a.place h.j (fun i _ => bounded_ok i h.s))
    (pair_ok (table_ok _ a.fromSlot h.s (fun i _ => optional_ok i (fun j _ => bounded_ok j h.j)))
    (pair_ok x1 (pair_ok y1 (pair_ok z1
    (pair_ok (table_ok _ a.keys h.j (fun i _ => optional_ok i
      (fun j _ => triple_ok j h.Ibound h.xbound h.ybound)))
    (pair_ok (table_ok _ a.ys h.ys (fun i _ => bounded_ok i h.u))
    (pair_ok (table_ok _ a.zs h.zs (fun i _ => bounded_ok i h.v))
    (pair_ok (table_ok _ a.target h.r (fun i _ => triple_ok i h.s h.u h.v)) t1))))))))

theorem file_ok (h : Ready a M) : (file I x y k m M).Good a := by
  exact via_ok _ _ _ a (dependent_ok (q:=tables I x y k m M) (header_ok h) (tables_ok h))
    (merge_split a)

end ThinMatmul.BudgetTransfer.Flat.Writing
