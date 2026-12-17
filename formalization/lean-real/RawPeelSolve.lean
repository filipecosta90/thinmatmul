import RawPeelRows

/-! Choose one check, consuming a bounded number of table scans.
The cutoff test can stop when either unary counter runs out. -/
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort.Repair.Peel
open PacketPeeling PacketRecovery RecursivePacket Sampler PacketExpansion
variable {I : Type} {M n b t k p d D w : ℕ}

variable {G : Fin b → List (Fin n)} {lost : Fin b → Bool} (g : Source M G lost)

def choice (G : Fin b → List (Fin n)) (lost : Fin b → Bool) (k : ℕ) (s : List (Fin n)) :
    Option (PacketPeeling.Repair (Fin n) (Fin b)) :=
  if s.length < k then none else
    match (List.finRange b).find? (Greedy.usableAt G lost s) with
    | none => none
    | some c =>
      match missing s (G c) with
      | [i] => some ⟨i,c,known s (G c)⟩
      | _ => none

theorem next_eq (G : Fin b → List (Fin n)) (lost : Fin b → Bool) (k t : ℕ)
    (s : List (Fin n)) :
    Greedy.solve G (List.finRange b) lost k (t+1) s =
      match choice G lost k s with
      | none => (s,[])
      | some r =>
        let z := Greedy.solve G (List.finRange b) lost k t (remove s r.dst)
        (z.1,r::z.2) := by
  rw [Greedy.solve,choice]
  split
  · rfl
  cases (List.finRange b).find? (Greedy.usableAt G lost s) with
  | none => rfl
  | some i =>
    dsimp only
    cases missing s (G i) with
    | nil => rfl
    | cons j l => cases l <;> rfl

def choosePrice (M : ℕ) := seekPrice M + rowPrice M + stride M

def Source.pick (k : ℕ) (s : List (Fin n)) (len : s.length ≤ 4*M) :
    Address (choice G lost k s) (choosePrice M) := by
  unfold choice
  if h : s.length < k then
    rw [ite_eq_left h]
    exact ⟨(none,stride M),rfl,Nat.le_add_left ..⟩
  else
    rw [ite_eq_right h]
    let v := g.seek s len
    rw [← v.hit]
    cases e : v.raw.1 with
    | none =>
      exact ⟨(none,v.raw.2+stride M),rfl,Nat.add_le_add_right (v.fee.trans (Nat.le_add_right ..)) _⟩
    | some c =>
      let u := g.parts s len c
      let fee := v.raw.2+u.raw.2+stride M
      have h : fee ≤ choosePrice M := Nat.add_le_add_right (Nat.add_le_add v.fee u.fee) _
      have m : u.raw.1.1 = missing s (G c) := congrArg Prod.fst u.hit
      have y : u.raw.1.2 = known s (G c) := congrArg Prod.snd u.hit
      dsimp only
      rw [← m]
      cases e : u.raw.1.1 with
      | nil => exact ⟨(none,fee),rfl,h⟩
      | cons i l =>
        cases l with
        | cons => exact ⟨(none,fee),rfl,h⟩
        | nil => exact ⟨(some ⟨i,c,u.raw.1.2⟩,fee),by dsimp only;rw [y],h⟩

def stepPrice (M : ℕ) := choosePrice M + memPrice M
def runPrice (M fuel : ℕ) := fuel*stepPrice M+8

theorem run_inc (M fuel : ℕ) : runPrice M (fuel+1) = runPrice M fuel+stepPrice M := by
  simp only [runPrice,Nat.succ_mul]
  omega

def Source.run (k fuel : ℕ) (s : List (Fin n)) (len : s.length ≤ 4*M) :
    Address (Greedy.solve G (List.finRange b) lost k fuel s) (runPrice M fuel) := by
  match fuel with
  | 0 =>
    rw [Greedy.solve]
    exact ⟨((s,[]),8),rfl,by simp [runPrice]⟩
  | fuel+1 =>
    let v := g.pick k s len
    rw [next_eq,run_inc,← v.hit]
    cases h : v.raw.1 with
    | none =>
      exact ⟨((s,[]),v.raw.2),rfl,(v.fee.trans (Nat.le_add_right ..)).trans (Nat.le_add_left ..)⟩
    | some a =>
      let r := eraseIdx s a.dst g.cap len
      have left : r.raw.1.length ≤ 4*M := by
        rw [r.hit];exact (List.length_filter_le ..).trans len
      let z := Source.run k fuel r.raw.1 left
      refine ⟨((z.raw.1.1,a::z.raw.1.2),z.raw.2+(v.raw.2+r.raw.2)),?_,
        Nat.add_le_add z.fee (Nat.add_le_add v.fee r.fee)⟩
      dsimp only
      rw [z.hit,r.hit]

theorem peel_size {G : Fin b → List (Fin n)} {lost : Fin b → Bool}
    {l u : List (Fin n)} {r : List (PacketPeeling.Repair (Fin n) (Fin b))}
    (h : Peels G (List.finRange b) lost l r u) : u.length ≤ l.length := by
  induction h with
  | stop => exact le_rfl
  | repair _ _ _ _ ih => exact ih.trans (List.length_filter_le ..)

end ThinMatmul.RawPort.Repair.Peel
