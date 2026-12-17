import MeshScanRegister

/-! Charge the interpreter even on rejected records. Each invocation of
the stack constructor that reaches the geometric itinerary pays for it,
regardless of a subsequent failure of a dimension or length check. -/
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}


open Splits.Mesh (accept_iff emit)
variable {k A K : ℕ} {s : Size}
local notation "RuntimeMeter" => Meter 150001 (@Issued)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def reserveOps (n d : ℕ) := 2^(83*d)*(n*d+2)^1000

def setupBill (m : RuntimeMeter) (u : Itinerary s 150001 A n d)
    (h : Issued u) (hn : 513 ≤ n) (hd : Φ n ≤ d) :=
  m.localBill u h hn hd + (n*d+2)^24 + (Counters.replay u).charge + reserveOps n d

def scanBase (k : ℕ) := 6000002*(k+20)
def scanDegree (k : ℕ) := scanBase k + 12

private theorem add_space {i j e : ℕ} (h : j ≤ (M+2)^e) (g : i≤j) :
    i+1 ≤ (M+2)^(e+2) ∧ j+2 ≤ (M+2)^(e+2) := by
  have y := Nat.mul_le_mul_left ((M+2)^e)
    (Nat.pow_le_pow_left (show 2≤M+2 by omega) 2)
  have p : 0 < (M+2)^e := Nat.pow_pos (by omega)
  rw [pow_add]
  constructor <;> omega

private theorem resources_plus (K : ℕ) (hk : 6000000 ≤ K) (hn : 513≤n) (ok : 2^(n*d)≤M) :
    resources 150001 n d + 1 ≤ (M+2)^(K+2) ∧
    fuel 150001 n d + 2 ≤ (M+2)^(K+2) := by
  apply add_space (fuel_degree hk hn ok)
  have hb : resources 150001 n d ≤ fuel 150001 n d := by
    apply Nat.le_mul_of_pos_right
    unfold expense
    positivity
  exact hb

theorem register_cost (K : ℕ) (hk : 6000000 ≤ K) (u : Itinerary s 150001 A n d)
    (hn : 513≤n) (ok : 2^(n*d)≤M) :
    (Counters.replay u).charge ≤ (M+2)^((K+2)*3) := by
  apply le_trans (Counters.replay_ok u hn).2.2
  have h := (resources_plus K hk hn ok).1
  have hd : d ≤ M := (Nat.le_mul_of_pos_left _ (show 0<n by omega)).trans
    (Nat.lt_two_pow_self.le.trans ok)
  let X := (M+2)^(K+2)
  have hp : 0 < X := Nat.pow_pos (by omega)
  have space : 2049*d+1 ≤ X := by
    refine le_trans ?_ (Nat.pow_le_pow_right (show 0<M+2 by omega) (by omega : 13≤K+2))
    rw [pow_succ' _ 12]
    have y := Nat.mul_le_mul_left (M+2)
      (Nat.pow_le_pow_left (show 2 ≤ M+2 by omega) 12)
    omega
  have z := Nat.mul_le_mul_right (2048*d) (Nat.pow_le_pow_left h 2)
  have q : 2048*d+1 ≤ X := by omega
  have v : 1 ≤ X^2 := Nat.pow_pos hp
  rw [pow_mul]
  change Counters.registerBill (resources 150001 n d) d ≤ X^3
  unfold Counters.registerBill
  calc
    _ ≤ (resources 150001 n d + 1)^2 * (2048*d) + X^2 := by
      rw [show 512*(resources 150001 n d+1)^2*(4*d) =
        (resources 150001 n d+1)^2*(2048*d) by ring]
      exact Nat.add_le_add_left v _
    _ ≤ X^2*(2048*d) + X^2 := Nat.add_le_add_right z _
    _ = X^2*(2048*d+1) := by rw [Nat.mul_succ]
    _ ≤ X^2*X := Nat.mul_le_mul_left _ q
    _ = X^3 := (pow_succ _ _).symm

theorem reserveOps_le (hn : 513≤n) (ok : 2^(n*d) ≤ M) :
    reserveOps n d ≤ (M+2)^1083 := by
  have nd : n*d ≤ M := Nat.lt_two_pow_self.le.trans ok
  have hd : 2^d ≤ M+2 := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.le_mul_of_pos_left d (show 0<n by omega))).trans (by omega)
  unfold reserveOps
  rw [mul_comm 83 d,pow_mul,show 1083=83+1000 by decide,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (Nat.pow_le_pow_left (by omega) _)

private theorem three_cost {a b c T K : ℕ} (hp : 2≤T)
    (p : a ≤ T^K) (q : b ≤ T^K) (r : c ≤ T^K) :
    a+b+c ≤ T^(K+2) := by
  rw [pow_add]
  have := Nat.mul_le_mul_left (T^K) (show 4 ≤ T^2 from Nat.pow_le_pow_left hp 2)
  omega

private theorem raise_bound {k l i : ℕ} (h : i ≤ (M+2)^k) (step : k≤l) : i ≤ (M+2)^l :=
  h.trans (Nat.pow_le_pow_right (by omega) step)

theorem setupBill_le (m : RuntimeMeter) (u : Itinerary s 150001 A n d)
    (h : Issued u) (hn : 513≤n) (hd : Φ n ≤ d) (ok : 2^(n*d)≤M) :
    setupBill m u h hn hd ≤ (M+2)^scanBase m.degree := by
  have pos : 0<M+2 := by omega
  have bill := (m.bound u h hn hd).trans (Nat.pow_le_pow_left (resources_plus 6000000 le_rfl hn ok).2 m.degree)
  rw [←pow_mul] at bill
  let e := 6000002*(m.degree+4)
  refine le_trans ?_ (Nat.pow_le_pow_right pos (show e+2 ≤ scanBase m.degree by unfold e scanBase;omega))
  exact three_cost (by omega) (bill.trans (Nat.pow_le_pow_right pos (by unfold e;omega)))
    (raise_bound (register_cost 6000000 le_rfl u hn ok) (by unfold e;omega))
    ((reserveOps_le hn ok).trans (Nat.pow_le_pow_right pos (by unfold e;omega)))

def primitiveFee (M : ℕ) := (M+2)^1000

def payStack (m : RuntimeMeter) (M : ℕ) (u : Item) (a b c n d : ℕ) : Option Item × ℕ :=
  if h : 0<u.a ∧ 0<u.b ∧ 0<u.c ∧ 2^(n*d) ≤ M ∧ a ≤ (n+2)^2 ∧
      Splits.Mesh.accept a b c n d = true then
    let ok := accept_iff.mp h.2.2.2.2.2
    have hd : Φ n ≤ d := by rw [Φ,BlockVariance.sigma,← Nat.mul_assoc]; exact ok.many
    let v := emit a b c n d ok
    let issued := Issued.ints ok h.2.2.2.2.1
    (some ⟨_,_,_,.batch u.plan h.1 h.2.1 h.2.2.1 v issued ok.big hd⟩,
      setupBill m v issued ok.big hd)
  else (none,0)

theorem payStack_spec (m : RuntimeMeter) (M : ℕ) (u : Item) (a b c n d : ℕ) :
    (payStack m M u a b c n d).1 = stack M u a b c n d ∧
    (payStack m M u a b c n d).2 ≤ (M+2)^scanBase m.degree := by
  unfold payStack stack
  split
  · rename_i ok
    exact ⟨rfl,setupBill_le m _ _ _ _ ok.2.2.2.1⟩
  exact ⟨rfl,Nat.zero_le _⟩

def payStep (m : RuntimeMeter) (M : ℕ) (t : Token) (prev : Option Item) : Option Item × ℕ :=
  match t.tag with
  | 0 => (some ⟨t.a,t.b,t.c,.direct t.a t.b t.c⟩,0)
  | 1 => (prev.bind (fun u => lay u t.a t.b t.c t.i t.j t.k),0)
  | 2 =>
    match prev with
    | none => (none,0)
    | some u => payStack m M u t.a t.b t.c t.i t.j
  | 3 => (prev.bind (fun u => twist u t.i t.j t.k),0)
  | _ => (none,0)

def paidParse (m : RuntimeMeter) (M : ℕ) : List Token → Option Item × ℕ
  | [] => (none,0)
  | t::l =>
    let prev := paidParse m M l
    let curr := payStep m M t prev.1
    (curr.1,prev.2 + curr.2 + primitiveFee M)

theorem paidParse_eq (m : RuntimeMeter) (M : ℕ) (l : List Token) :
    (paidParse m M l).1 = parse M l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [paidParse,parse]
    simp only [ih,payStep]
    generalize t.tag = x
    rcases x with _ | _ | _ | _ | x
    · rfl
    · rfl
    · cases parse M l with
      | none => rfl
      | some u => exact (payStack_spec ..).1
    · rfl
    rfl

theorem payStep_le (m : RuntimeMeter) (M : ℕ) (t : Token) (prev : Option Item) :
    (payStep m M t prev).2 ≤ (M+2)^scanBase m.degree := by
  unfold payStep
  split
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases prev with
    | none => exact Nat.zero_le _
    | some u => exact (payStack_spec ..).2
  · exact Nat.zero_le _
  exact Nat.zero_le _

theorem primitive_le (M k : ℕ) : primitiveFee M ≤ (M+2)^scanBase k :=
  Nat.pow_le_pow_right (by omega) (by unfold scanBase; omega)

theorem paidParse_le (m : RuntimeMeter) (M : ℕ) (l : List Token) :
    (paidParse m M l).2 ≤ 2*((M+2)^scanBase m.degree)*l.length := by
  induction l with
  | nil => simp [paidParse]
  | cons t l ih =>
    have h := payStep_le m M t (paidParse m M l).1
    have q := primitive_le M m.degree
    rw [paidParse,List.length_cons,Nat.mul_succ]
    dsimp only
    omega

def finishRead (M a b c : ℕ) : Option Item → Option (Recipe a b c)
  | none => none
  | some ⟨i,j,k,p⟩ =>
    if h : i=a ∧ j=b ∧ k=c then
      if p.length ≤ 11 ∧ ∀ j ∈ p.args, j ≤ M then
        some (h.1 ▸ h.2.1 ▸ h.2.2 ▸ p)
      else none
    else none

def scan (m : RuntimeMeter) (M a b c : ℕ) (l : List Token) : Option (Recipe a b c) × ℕ :=
  let q := paidParse m M l
  (finishRead M a b c q.1,q.2+primitiveFee M)

def scanFee (m : RuntimeMeter) (M a b c : ℕ) (l : List Token) :=
  (scan m M a b c l).2

theorem scan_eq (m : RuntimeMeter) (M a b c : ℕ) (l : List Token) :
    (scan m M a b c l).1 = read M a b c l := by
  simp only [scan,read,paidParse_eq]
  cases parse M l with
  | none => rfl
  | some u => cases u; rfl

theorem scan_length (m : RuntimeMeter) {l : List Token} (len : l.length ≤ 11) :
    scanFee m M a b c l ≤ (M+2)^scanDegree m.degree := by
  have p := Nat.mul_le_mul_left (2*((M+2)^scanBase m.degree)) len
  have q := primitive_le M m.degree
  have r := paidParse_le m M l
  have x := Nat.mul_le_mul_left ((M+2)^scanBase m.degree)
    (Nat.pow_le_pow_left (show 2≤M+2 by omega) 12)
  rw [scanDegree,pow_add]
  change (paidParse m M l).2+primitiveFee M ≤ _
  omega

theorem scan_bound (m : RuntimeMeter) {l : List Token} (h : l ∈ records (window M))
    (_ha : a≤M) (_hb : b≤M) (_hc : c≤M) :
    scanFee m M a b c l ≤ (M+2)^scanDegree m.degree :=
  scan_length m (records_exact.mp h).1

end ThinMatmul.Aspect.Mesh
