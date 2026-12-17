import PlaceWireTransport

/-! Initialize the numerical X header using linear powering chains.
The last cubic term pays for the integer exponents, both dyadic
parameters and the final addition. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
open Cascade.Compile (Poly)
open Population (ell r)
open SingleRun.Spare (active volume start)
variable {n d L : ℕ}

def initial (L n d : ℕ) : Invoice Header :=
  let v := volume n d
  let a := (2*L-12)*v
  let b := 20532*d + 480*v
  let c := L*d
  let x := Pool.power 2 a
  let y := Pool.power 2 b
  let z := Pool.power 2 c
  ⟨⟨x.value+y.value,z.value,z.value⟩,x.bits+y.bits+z.bits+128*(n+L+d+a+b+c+64)^3⟩

theorem initial_ok (L n d : ℕ) :
    (initial L n d).value = input (start L n d) (RunLoans.initial L d) := by
  simp only [initial,Pool.power_eq]
  rfl

def exponentLimit (L n : ℕ) :=
  let V := n^5*(n*n)*n
  2*L*V + (20532*n^5+480*V) + L*n^5

def startPrice (L n : ℕ) :=
  let T := exponentLimit L n
  let P := 4+T*Pool.unitPrice (2+2*T)
  P+P+P+128*(n+L+n^5+T+T+T+64)^3

theorem initial_le (L : ℕ) (hn : 513 ≤ n) (hd : d ≤ n^5) :
    (initial L n d).bits ≤ startPrice L n := by
  have h : 257 ≤ n := by omega
  have e : ell n ≤ n := by
    unfold ell;have := Nat.log2_le_self (n-1);omega
  have u := (Population.mesh_size h).2.1
  have k : volume n d ≤ n^5*(n*n)*n := by unfold volume;gcongr
  have a : (2*L-12)*volume n d ≤ 2*L*(n^5*(n*n)*n) := Nat.mul_le_mul (Nat.sub_le ..) k
  have b : 20532*d+480*volume n d ≤ 20532*n^5+480*(n^5*(n*n)*n) := by gcongr
  have c := Nat.mul_le_mul_left L hd
  let T := exponentLimit L n
  have a' : (2*L-12)*volume n d ≤ T :=
    a.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have b' : 20532*d+480*volume n d ≤ T :=
    b.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have c' : L*d ≤ T := c.trans (Nat.le_add_left ..)
  have pow (v : ℕ) (hv : v ≤ T) :
      (Pool.power 2 v).bits ≤ 4+T*Pool.unitPrice (2+2*T) :=
    (Pool.power_cost (le_refl 2) hv (le_refl _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) 4)
  simp only [initial,startPrice]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (pow _ a') (pow _ b')) (pow _ c')) (by gcongr)

theorem startPrice_poly (L : ℕ) : Poly (startPrice L) := by
  have c := Poly.constant
  have n := Poly.linear
  have d := n.power 5
  have v := (d.mul (n.mul n)).mul n
  have t : Poly (exponentLimit L) :=
    (((c (2*L)).mul v).add (((c 20532).mul d).add ((c 480).mul v))).add ((c L).mul d)
  have w := (c 2).add ((c 2).mul t)
  have u := ((c 16).mul (((w.add w).add (c 8)).power 2)).add (c 16)
  have p := (c 4).add (t.mul u)
  have a := (((((n.add (c L)).add d).add t).add t).add t).add (c 64)
  exact ((p.add p).add p).add ((c 128).mul (a.power 3))

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
