import RamFlatLabels

/-! Aggregate the initial register decoding, root tests, mask tables,
panel indexing and bucket dispatch over an extracted three-step
script. The resulting bound applies to the listed passes. The internal
generation of the component adder DAGs and the replication pass for
the linear maps remain separate, as does the cost of selecting the
three lists themselves. -/
namespace ThinMatmul.WordRAM
open Straight
namespace Flat
variable {a b c d : ℕ}
namespace Archive

def panels {a b c d : ℕ} : Archive a b c d → ℕ
  | .start .. => 0
  | .step prev _ _ _ _ hu hv _ _ => prev.panels + Choice.price hu hv

theorem panels_bound (s : Archive a b c d) (r : ℕ) (h : s.size ≤ r) :
    s.panels ≤ d * Choice.limit r := by
  induction s with
  | start => simp [panels]
  | step prev L _ _ _ hu hv _ _ ih =>
    rw [size,Frame.size] at h
    rw [panels,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (Choice.price_bound hu hv (by omega) (by omega))

def setup (s : Archive a b c d) := s.unpackCost + s.routing + s.panels

def budget (d n : ℕ) := 40000*(n+1)^3+d*share d n+d*Choice.limit n

theorem setup_bound (s : Script a b c d) :
    (extract s).setup ≤ budget d (extract s).size :=
  Nat.add_le_add (Nat.add_le_add (polynomial _) (routing_bound s)) (panels_bound _ _ le_rfl)

end Archive
namespace Data

def finalCode (v : Data a b c) : Code v.last :=
  let c := Code.unpack v.records
  ⟨c.fields,c.room,c.names⟩

def innerCode (v : Data a b c) : Code v.middle :=
  let c := Code.unpack v.records
  ⟨c.fields,c.room,c.names⟩

def Ready (v : Data a b c) :=
  v.Loaded ∧ v.records.setup ≤ Archive.budget 3 v.records.size ∧
    (v.finalCode.use.tape.length < 2^v.last.bits ∧
      ∀ z ∈ v.finalCode.use.tape, z < 2^v.last.bits) ∧
    (v.innerCode.use.tape.length < 2^v.middle.bits ∧
      ∀ z ∈ v.innerCode.use.tape, z < 2^v.middle.bits)

theorem ready (u : Offer a b c) : (store u).Ready := by
  refine ⟨loaded u,Archive.setup_bound u.script,?_,?_⟩
  · rw [Code.use_ok]
    exact Named.fits_bits _
  · rw [Code.use_ok]
    exact Named.fits_bits _

end Data
end Flat

namespace Provision
variable {q : Request} {result : Backend → Prop}

theorem priced_middle (h : Provision q false result) :
    ∃ v : Flat.Data q.a q.b q.c, v.Ready ∧ result v.innerCode.use.provide := by
  obtain ⟨u,ok,_⟩ := h.possible
  obtain ⟨good,limit⟩ := u.middle.available ok
  refine ⟨Flat.store u,Flat.Data.ready u,h.run _ ?_⟩
  rw [Flat.Code.use_ok,Flat.Data.middle_store]
  exact ⟨_,Named.provide_ok _ _,good,limit⟩

theorem priced_last (h : Provision q true result) :
    ∃ v : Flat.Data q.a q.b q.c, v.Ready ∧ result v.finalCode.use.provide := by
  obtain ⟨u,_,ok⟩ := h.possible
  obtain ⟨good,limit⟩ := u.last.available ok
  refine ⟨Flat.store u,Flat.Data.ready u,h.run _ ?_⟩
  rw [Flat.Code.use_ok,Flat.Data.last_store]
  exact ⟨_,Named.provide_ok _ _,good,limit⟩

end Provision
end ThinMatmul.WordRAM
