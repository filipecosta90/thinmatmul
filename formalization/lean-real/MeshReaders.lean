import MeshSplit
import MeshRouteSizes

/-! The direct digit tables are independent of the spectator coordinates.
Produce both tables from the actual job. For each potential source,
including discarded residues, the debit covers the signed arithmetic
and a full index test. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open IntegralAlgebra Modular.Charge
open PackedBranch (Job)
open BatchRestriction (cells)
open VectorBranch.Fork (Digit address label)
open VectorBranch.Residue (position)
open Recover.Direct (items)
open Cascade.Compile (Poly sum_bounded)
variable {m p u v n N : ℕ} {hm : 0 < m}

def indexCost (N : ℕ) := 64*(N+2)^6

def price {x : K hm} (N : ℕ) (u : Ticket (ticks p) x) :=
  traffic u + (u.ops+1)*indexCost N

def itemCap (N : ℕ) :=
  ticks (2*N)*(3*(ticks (2*N)+2)) + (ticks (2*N)+1)*indexCost N

theorem price_le {x : K hm} (u : Ticket (ticks p) x) (small : p+1 ≤ 2*N) :
    price N u ≤ itemCap N := by
  have low := u.paid
  unfold ticks at low
  unfold price traffic itemCap ticks
  gcongr <;> omega

def digitPage (N : ℕ)
    (F : Digit p u v → BatchRestriction.Cell p n → K hm)
    (get : ∀ y x, Ticket (ticks p) (F y x)) (r : ℕ) :=
  let row := fun x : BatchRestriction.Cell p n =>
    let ys := items p u v
    let zs := ys.filter (fun y => decide (position y % r = x.2.val % r))
    (zs.map (fun y => (get y x).raw.val), (ys.map (fun y => price N (get y x))).sum)
  let b := (BatchRestriction.cells p n).entries.map row
  (b.map Prod.fst,(b.map Prod.snd).sum)

theorem digitPage_ok
    (F : Digit p u v → BatchRestriction.Cell p n → K hm)
    (get : ∀ y x, Ticket (ticks p) (F y x)) (r : ℕ) :
    (digitPage N F get r).1.map (List.map (tower m).D.embed) =
    (BatchRestriction.cells p n).entries.map (fun x =>
      ((items p u v).filter (fun y => decide (position y % r = x.2.val % r))).map
        (fun y => Recover.integral hm (F y x))) := by
  have eq (y x) := (get y x).raw.integral
  simp only [digitPage,eq,List.map_map,Function.comp_def]

def digitCap (N : ℕ) := (2*N*N)*((2*N*N)*itemCap N)

theorem digitPage_le
    (F : Digit p u v → BatchRestriction.Cell p n → K hm)
    (get : ∀ y x, Ticket (ticks p) (F y x)) (r : ℕ)
    (count : (p+2)*u+v = (p+1)*n) (small : p+1 ≤ 2*N) (len : n ≤ N) :
    (digitPage N F get r).2 ≤ digitCap N := by
  have h : (BatchRestriction.cells p n).entries.length ≤ 2*N*N := by
    change (BatchRestriction.cells p n).size ≤ _
    rw [BatchRestriction.cells,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
    exact Nat.mul_le_mul small len
  have e : (items p u v).length ≤ 2*N*N := by
    rw [items,List.length_ofFn,count]
    exact Nat.mul_le_mul small len
  simp only [digitPage,List.map_map,Function.comp_def]
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ h)
  intro x _
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ e)
  exact fun y _ => price_le (get y x) small

def inputDigits (hm : 0<m) (j : Job) (N : ℕ) :=
  digitPage (hm:=hm) (n:=j.b+j.r) (u:=j.b) (v:=j.c+j.a) (p:=j.p) N
    (fun y x => BinarySplit.inputMap j.a j.b j.c j.r (label y) (address y) x)
    (fun y x => give hm j.a j.b j.c j.r (label y) (address y) x) j.r

def outputDigits (hm : 0<m) (j : Job) (N : ℕ) :=
  digitPage (hm:=hm) (n:=j.b+j.r+j.a) (u:=j.b+j.a) (v:=j.c) (p:=j.p) N
    (fun y x => BinarySplit.outputMap j.a j.b j.c j.r (label y) (address y) x)
    (fun y x => readSplit hm j.a j.b j.c j.r (label y) (address y) x) j.r

def localDigits (hm : 0<m) (N : ℕ) (j : Job) :=
  if j.batch.s = 0 then (([],[]),0) else
    let x := inputDigits hm j N
    let z := outputDigits hm j N
    ((x.1,z.1),x.2+z.2)

theorem localDigits_le (hm : 0<m) (j : Job)
    (high : RouteSize.Live N j) (small : j.p+1 ≤ 2*N) :
    (localDigits hm N j).2 ≤ digitCap N + digitCap N := by
  unfold localDigits
  split
  · exact Nat.zero_le _
  rename_i pos
  obtain ⟨u,_⟩ := high (Nat.pos_of_ne_zero pos)
  have y : (j.p+2)*j.b+(j.c+j.a) = (j.p+1)*(j.b+j.r) := by
    rw [Nat.mul_add (j.p+1),j.size]; ring
  have z : (j.p+2)*(j.b+j.a)+j.c = (j.p+1)*(j.b+j.r+j.a) := by
    rw [Nat.mul_add (j.p+1),Nat.mul_add (j.p+1),j.size];ring
  refine Nat.add_le_add ?_ ?_
  · unfold inputDigits
    exact digitPage_le _ _ _ y small (by omega)
  unfold outputDigits
  exact digitPage_le _ _ _ z small (by omega)

theorem digit_poly : Poly digitCap := by
  unfold digitCap itemCap ticks indexCost
  repeat' first | apply Poly.add | apply Poly.mul | apply Poly.power | apply Poly.constant | exact Poly.linear

end ThinMatmul.Aspect.Mesh.Trace
