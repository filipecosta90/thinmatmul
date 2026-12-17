import PlaceWireLaneRows

/-! The filter cost is charged on the full cube of residues, including
all rejected proposals. The accepted list is computed once. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open PackedHistory (Batch)
open PackedRestriction (Tag tags)
open PackedDigit (cross cross_length)
open PackedDigit.Sum (modulus)
open SingleRun (radix)
open Cascade.Compile (Poly)
variable {n W : ℕ} {l : List Batch}

def proposals (B : ℕ) : Invoice (List PackedDigit.Triple) :=
  let m := modulus B
  let r := PackedDigit.interval 0 m
  let q := cross r (cross r r)
  ⟨q.filter (PackedDigit.Sum.check B),128*(q.length+1)*(m+16)^2⟩

theorem proposals_eq (B : ℕ) : (proposals B).value = PackedDigit.Sum.schedule B := rfl

def cartTags (r : List PackedDigit.Triple) : (l : List Batch) → Invoice (List (Tag l))
  | [] => ⟨[()],4⟩
  | _::l =>
    let z := cartTags r l
    ⟨cross r z.value,z.bits+expandFee r.length z.value.length⟩

theorem cartTags_eq (B : ℕ) (l : List Batch) :
    (cartTags (proposals B).value l).value = tags B l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [cartTags,tags,ih];rfl

theorem cartTags_le (B : ℕ) (p : 0 < (tags B l).length) (h : (tags B l).length ≤ W) :
    (cartTags (proposals B).value l).bits ≤ 4+l.length*expandMax W := by
  induction l with
  | nil => simp [cartTags]
  | cons b l ih =>
    rw [tags,cross_length] at p h
    have le := ih (Nat.pos_of_mul_pos_left p)
      ((Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right p)).trans h)
    rw [cartTags,List.length_cons,Nat.succ_mul l.length,← Nat.add_assoc]
    dsimp only
    rw [cartTags_eq,proposals_eq]
    exact Nat.add_le_add le (expand_le p h)

def proposalPrice (n : ℕ) :=
  let M := 8*((2*n+2)^40)^4
  128*(M^3+1)*(M+16)^2

theorem proposals_le (n : ℕ) : (proposals (radix n)).bits ≤ proposalPrice n := by
  have cap : 2^Population.ell n ≤ 2*n+2 := by
    rw [Population.ell,pow_succ]
    by_cases e : n-1=0
    · rw [e];simp
    have h := Nat.log2_self_le e
    omega
  have B : radix n ≤ (2*n+2)^40 := by
    rw [radix,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left cap _
  have C : modulus (radix n) ≤ 8*((2*n+2)^40)^4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left B _)
  simp only [proposals,cross_length,PackedDigit.interval,List.length_map,List.length_range,
    proposalPrice]
  rw [show ∀ t : ℕ, t * (t*t) = t^3 by intro t;ring]
  gcongr

theorem proposal_poly : Poly proposalPrice := by
  have c := Poly.constant
  have M := (c 8).mul (((((c 2).mul Poly.linear).add (c 2)).power 40).power 4)
  exact ((c 128).mul ((M.power 3).add (c 1))).mul ((M.add (c 16)).power 2)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
