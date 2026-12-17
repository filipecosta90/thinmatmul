import RawPeelTest

/-! Read the finite check table, partition each row and locate the first
usable check in order. The two partitions are generated independently. -/
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort.Repair.Peel
open PacketPeeling PacketRecovery RecursivePacket Sampler PacketExpansion
variable {I : Type} {M n b t k p d D w : ℕ}

structure Source (M : ℕ) (G : Fin b → List (Fin n)) (lost : Fin b → Bool) where
  rows : Encoder.Rows G (List.finRange b)
  rank : b ≤ 4*M
  cap : n ≤ 4*M
  size : Encoder.edges G (List.finRange b) ≤ 96*M
  bit : ∀ i, Address (lost i) (lostPrice M + stride M)

def rowPrice (M : ℕ) := stride M + 2*scan (96*M) (memPrice M+4)
def testPrice (M : ℕ) := rowPrice M + (lostPrice M+stride M) + stride M
def seekPrice (M : ℕ) := scan (4*M) (testPrice M)+stride M

variable {G : Fin b → List (Fin n)} {lost : Fin b → Bool} (g : Source M G lost)

def Source.fetch (i : Fin b) : Address (G i) (stride M) := by
  let v := probe g.rows.val i.val (by simp [g.rows.property])
  exact (v.relax (by have := g.rank;unfold stride;omega)).replace (by simp [g.rows.property])

def Source.parts (s : List (Fin n)) (len : s.length ≤ 4*M) (i : Fin b) :
    Address (missing s (G i),known s (G i)) (rowPrice M) := by
  let e := g.fetch i
  have z : e.raw.1.length ≤ 96*M := by
    rw [e.hit]
    apply Nat.le_trans _ g.size
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr
      ⟨i,List.mem_finRange _,rfl⟩)
  let u := marked (fun j => decide (j ∈ s))
    (fun j => (member j s g.cap len).charge 4) e.raw.1
  let k (j : Fin n) : Address (decide (j ∉ s)) (memPrice M+4) :=
    let t := member j s g.cap len
    ⟨(!t.raw.1,t.raw.2+4),by simp [t.hit],Nat.add_le_add_right t.fee _⟩
  let v := marked _ k e.raw.1
  refine ⟨((u.raw.1,v.raw.1),e.raw.2+u.raw.2+v.raw.2),?_,?_⟩
  · dsimp only
    rw [u.hit,v.hit,e.hit]
    rfl
  · dsimp only
    have := e.fee
    have := u.fee.trans (scan_mono z _)
    have := v.fee.trans (scan_mono z _)
    unfold rowPrice
    omega

def only : List I → Bool
  | [_] => true
  | _ => false

theorem only_ok (l : List I) : only l = decide (l.length = 1) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _::_::_ => rfl

def Source.test (s : List (Fin n)) (len : s.length ≤ 4*M) (i : Fin b) :
    Address (Greedy.usableAt G lost s i) (testPrice M) := by
  let u := g.parts s len i
  let a := g.bit i
  refine ⟨(!a.raw.1 && only u.raw.1.1,u.raw.2+a.raw.2+8),?_,?_⟩
  · simp [u.hit,a.hit,only_ok,Greedy.usableAt,PacketPeeling.singleton]
  · exact Nat.add_le_add (Nat.add_le_add u.fee a.fee) (step_size _)

def Source.seek (s : List (Fin n)) (len : s.length ≤ 4*M) :
    Address ((List.finRange b).find? (Greedy.usableAt G lost s)) (seekPrice M) := by
  let v := marked _ (g.test s len) (List.finRange b)
  refine ⟨(v.raw.1.head?,v.raw.2+8),by simp [v.hit],?_⟩
  exact Nat.add_le_add (v.fee.trans (scan_mono (by rw [List.length_finRange];exact g.rank) _))
    (step_size _)

end ThinMatmul.RawPort.Repair.Peel
