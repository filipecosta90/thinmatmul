import RawEncoderBuild

/-! Materialized variants of all adder combinators used by the packet
encoder. The cost increments depend on wire counts, not on prior prices. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair.Encoder
open PacketRecovery RecursivePacket RecursivePacket.Compile
variable {I J O P R : Type} {s t p q k L M : ℕ}

variable {c : Adder O I}

def Engine.tapped (x : Engine c p) :
    Engine (tap c) (p+64*(c.cost+1)) := by
  let h : Engine (.finish (@some (I ⊕ O))) 9 := Engine.emit _ (fun j => Read.ret _)
  exact (x.connect h id (fun i => Read.ret _)).widen (by rw [Adder.cost];omega)

def Engine.thenRun {d : Adder P O} (x : Engine c p) (y : Engine d q) :
    Engine (Compile.seq c d) (p+q+128*(c.cost+d.cost+1)) := by
  let f : O → Option (I ⊕ O) := some ∘ Sum.inr
  let b := y.redirect f (fun j => Read.ret _)
  exact (x.connect b id (fun i => Read.ret _)).widen (by have := rebase_cost f d;omega)

def Engine.wired (x : Engine c p) (pick : P → O) (r : ∀ j, Read (pick j) t) :
    Engine (rewire c pick) (p+t+256*(c.cost+1)) := by
  let h := Engine.emit (some ∘ pick) (fun j =>
    (⟨(some (r j).out.1,(r j).out.2+2),congrArg some (r j).hit,
      Nat.add_le_add_right (r j).fee 2⟩ : Read ((some ∘ pick) j) (t+2)))
  exact (x.thenRun h).widen (by rw [Adder.cost];omega)

def Engine.paired {d : Adder P I} (x : Engine c p) (y : Engine d q) :
    Engine (Compile.pair c d) (p+q+512*(c.cost+d.cost+1)) := by
  let f : I → Option (I ⊕ O) := some ∘ Sum.inl
  let g : O ⊕ P → ((I ⊕ O) ⊕ P) := Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
  let t := (y.redirect f (fun _ => (Read.ret _).spend 2)).tapped
  let e : ∀ j, Read (g j) 8 := fun j =>
    match j with
    | .inl a => ⟨(.inl (.inr a),8),rfl,le_rfl⟩
    | .inr b => ⟨(.inr b,8),rfl,le_rfl⟩
  refine (x.connect (t.wired g e) id (fun _ => Read.ret _)).widen ?_
  have hr := rebase_cost f d
  have ht := tap_cost (rebase f d)
  have hw := rewire_cost (tap (rebase f d)) g
  omega

end ThinMatmul.RawPort.Repair.Encoder
