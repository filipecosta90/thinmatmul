import RamWireArchive
import TraceStored
import RamProbePaid
namespace ThinMatmul.Cascade.Compile
open WordRAM.Flat
variable {d : ℕ}

set_option maxHeartbeats 700000 in
theorem archive_poly (d : ℕ) : Poly (Archive.limit d) := by
  have h := Poly.linear
  have p := h.add (Poly.constant 1)
  have g : Poly (WordRAM.Flat.envelope d) :=
    ((Poly.constant (growth^d)).mul (p.power (4*d+2))).mul (Poly.constant 10)
  have a := (g.add h).add (Poly.constant 1)
  have chip : Poly Choice.bits := (Poly.constant 262144).mul p
  have pick : Poly Choice.limit :=
    ((h.mul ((Poly.constant (128*262144)).mul (chip.power 2))).add
      ((Poly.constant 2048).mul (h.power 11))).add
      ((Poly.constant 65536).mul (((((Poly.constant 100000000000).mul h).mul h).add
        (Poly.constant 1)).power 3))
  have share : Poly (Archive.share d) := (Poly.constant 512000).mul (a.power 11)
  have b : Poly (Archive.budget d) :=
    (((Poly.constant 40000).mul (p.power 3)).add ((Poly.constant d).mul share)).add
      ((Poly.constant d).mul pick)
  have r : Poly (Archive.allowanceFor d) :=
    (Poly.constant (d+1)).mul ((Poly.constant 39).mul g)
  have bill : Poly (fun n => Archive.allotment (Archive.allowanceFor d n) d n) :=
    (Poly.constant 72).mul (((((Poly.constant 100000000000).mul (a.power 3)).add r).add
      (Poly.constant 1)).power 3)
  have z : Poly Archive.maxPanel :=
    ((((Poly.constant 3000000000).mul h).mul h).add (Poly.constant 32)).mul
      (((Poly.constant 200000000001).mul h).mul h)
  exact ((b.add r).add ((Poly.constant d).mul bill)).add ((Poly.constant d).mul z)

/-- Allow a full physical table lookup at every visit. The extra
one also covers a single direct query to the stored program. -/
def inspected {a b c d : ℕ} (v : Archive a b c d) :=
  (v.measured+1)*(v.physicalProbe+1) + v.physicalSetup

def ceilingFee (d n : ℕ) :=
  (Archive.limit d n+1)*(2^30*(n+1)^2+1) + d*(2^46*(n+1)^3)

theorem inspection_bound {a b c d : ℕ} (p : Straight.Script a b c d) :
    inspected (extract p) ≤ ceilingFee d (extract p).size := by
  obtain ⟨s,x⟩ := Archive.physical_bound p
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ (Archive.measured_bound p))
    (Nat.succ_le_succ x)) s

theorem ceiling_poly (d : ℕ) : Poly (ceilingFee d) := by
  have h := Poly.linear.add (Poly.constant 1)
  exact (((archive_poly d).add (Poly.constant 1)).mul
    (((Poly.constant (2^30)).mul (h.power 2)).add (Poly.constant 1))).add
    ((Poly.constant d).mul ((Poly.constant (2^46)).mul (h.power 3)))

theorem archive_price (d k : ℕ) :
    ∃ r : ℕ, ∀ {a b c N : ℕ} (p : Straight.Script a b c d),
      (extract p).size ≤ (N+2)^k → inspected (extract p) ≤ (N+2)^r := by
  obtain ⟨m,h⟩ := ceiling_poly d
  obtain ⟨r,u⟩ := ((((Poly.linear.add (Poly.constant 2)).power k).add (Poly.constant 2)).power m)
  refine ⟨r,?_⟩
  intro a b c N p e
  exact (inspection_bound p).trans ((h _).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right e 2) m).trans (u _)))

end ThinMatmul.Cascade.Compile
