import RawBank

/-! A materialized adder, its terminal lookup and a separate account
for building the adder. The compiler visits an old adder once to
redirect its inputs. At a step it reads the two new operands. A missing
operand deletes the addition. A present pair creates one new step. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair.Encoder
open PacketRecovery RecursivePacket RecursivePacket.Compile
variable {I J O P R : Type} {s t p q k L M : ℕ}

structure Result (c : Adder O I) (t k : ℕ) where
  code : Adder O I
  cash : ℕ
  last : Terminal t code
  hit : code = c
  paid : cash ≤ k

def Result.cast {c d : Adder O I} (r : Result c t k) (h : c = d) : Result d t k :=
  ⟨r.code,r.cash,r.last,r.hit.trans h,r.paid⟩

def Result.bill {c : Adder O I} (r : Result c t k) (cost : ℕ)
    (h : k + cost ≤ q) : Result c t q :=
  ⟨r.code,r.cash+cost,r.last,r.hit,(Nat.add_le_add_right r.paid _).trans h⟩

def Result.cons {c : Adder O (Option I)} (r : Result c t k) (x y : I) :
    Result (.step x y c) t k :=
  ⟨.step x y r.code,r.cash,by rw [Terminal];exact r.last,congrArg (Adder.step x y) r.hit,r.paid⟩

def renumber {I J : Type} {p : ℕ} (r : J → Option I) (c : Adder O J)
    (read : ∀ j, Read (r j) p) (endpoints : Terminal t c)
    (room : p + t + 8*(c.cost+1) ≤ L) :
    Result (rebase r c) L ((c.cost+1)*(4*L)) := by
  match c with
  | .finish out =>
    rw [Terminal] at endpoints
    rw [Adder.cost] at room
    rw [rebase]
    refine ⟨ .finish (fun o => (out o).bind r),8,?_,rfl,?_⟩
    · rw [Terminal]
      intro j
      let z := endpoints j
      change Read ((out j).bind r) L
      rw [← z.hit]
      cases h : z.out.1 with
      | none =>
        exact ((Read.ret none).spend (z.out.2+4)).widen (by have := z.fee;omega)
      | some i =>
        exact ((read i).spend (z.out.2+4)).widen (by have := z.fee;omega)
    · rw [Adder.cost,zero_add,one_mul];omega
  | .step a b c =>
    rw [Terminal] at endpoints
    rw [Adder.cost] at room
    let x := read a
    let y := read b
    let fee := x.out.2+y.out.2+16
    have fee_bound : (c.cost+1)*(4*L)+fee ≤ ((Adder.step a b c).cost+1)*(4*L) := by
      unfold fee
      rw [Adder.cost,Nat.add_assoc 1 c.cost 1,Nat.add_mul 1 (c.cost+1),one_mul]
      have := x.fee
      have := y.fee
      omega
    rw [rebase,← x.hit,← y.hit]
    cases ea : x.out.1 with
    | none =>
      let g (j : Option J) := j.elim y.out.1 r
      let f : ∀ j, Read (g j) (p+4) := by
        intro j
        cases j with
        | none => exact (Read.ret y.out.1).widen (by omega)
        | some i => exact (read i).spend 4
      exact (renumber g c f endpoints (by omega)).bill fee fee_bound
    | some i =>
      cases eb : y.out.1 with
      | none =>
        let g (j : Option J) := j.elim (some i) r
        let f : ∀ j, Read (g j) (p+4) := by
          intro j
          cases j with
          | none => exact (Read.ret (some i)).widen (by omega)
          | some a => exact (read a).spend 4
        exact (renumber g c f endpoints (by omega)).bill fee fee_bound
      | some k =>
        let g (j : Option J) := j.elim (some none) (fun a => (r a).map some)
        let f : ∀ j, Read (g j) (p+4) := by
          intro j
          cases j with
          | none => exact (Read.ret (some none)).widen (by omega)
          | some a =>
            let z := read a
            exact ⟨(z.out.1.map some,z.out.2+4),congrArg (Option.map some) z.hit,Nat.add_le_add_right z.fee _⟩
        exact ((renumber g c f endpoints (by omega)).cons i k).bill fee fee_bound

end ThinMatmul.RawPort.Repair.Encoder
