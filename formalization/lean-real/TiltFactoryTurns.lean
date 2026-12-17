import TiltFactoryScores

/-! Consume the orientation tape in chronological order. One tagged
item determines both exchanges, including the change of the labels
of the second and third axes. No score needs to be queried again. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5600
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
open ThinMatmul.Dyadic (Pair band visits stride schedule level)
open RunClock (Config Counts Rule)
open PackedHistory (Batch)
open Sweep.Trial (divCost)
open Cascade.Compile (Poly)
variable {n j M s h d q N : ℕ}

theorem find_ok {t : Tape} {p : Pair} {i : Bool}
    (nd : (t.map Prod.fst).Nodup) (mem : (p,i) ∈ t) : find p t = i := by
  induction t with
  | nil => contradiction
  | cons z t ih =>
    obtain ⟨x,y⟩ := z
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq|hit
    · cases eq; simp [find]
    have ne : p ≠ x := by
      intro eq; subst x; exact nd.1 (List.mem_map_of_mem (a:=(p,i)) (f:=Prod.fst) hit)
    rw [find,ite_eq_right ne]
    exact ih nd.2 hit

theorem tagged (n j : ℕ) :
    (cache n j).rows =
    (ActualGains.pairs n).map (fun p => (p,IntegerChoice.binary j n n p)) := by
  have eq : (cache n j).rows.map Prod.fst = ActualGains.pairs n := rows_eq ..
  have nd := IntegerChoice.unique n
  change (ActualGains.pairs n).Nodup at nd
  rw [←eq] at nd
  rw [← eq,List.map_map,← binary_eq]
  conv => lhs; rw [← List.map_id (cache n j).rows]
  apply List.map_congr_left
  rintro ⟨p,i⟩ hit
  simp only [id,Function.comp_apply,find_ok nd hit]

def fixed (n M : ℕ) (y : Bool) : Config := ⟨n,M,fun _ => y⟩

def mass (c : Counts) := c.x+c.y+c.z

theorem mass_rule (r : Rule) (c : Counts) : mass (r.step c) = mass c := by
  have a := r.fit c.y
  have b := r.fit c.z
  simp only [mass,Rule.step]
  omega

theorem mass_side (c : Counts) (y : Bool) : mass (c.side y) = mass c := by
  cases y <;> simp [Counts.side,mass]; omega

theorem mass_turn (c : Counts) : mass c.turn = mass c := by
  simp only [Counts.turn,mass];omega

theorem mass_advance (a : Config) (p : Pair) (c : Counts) :
    mass (a.advance p c) = mass c := by
  simp only [Config.advance,Config.next,mass_side,mass_turn,mass_rule]

def range (n M : ℕ) (p : Pair) (c : Counts) := mass c+2*n+2*M+p.u+p.h+16

theorem fractions (p : Pair) (c : Counts) {m : ℕ} (small : m ≤ mass c) :
    m*(n+2*M) ≤ range n M p c ^ 2 ∧
    m*(2*n-(n+2*M)) ≤ range n M p c ^ 2 ∧
    2*n*p.u ≤ range n M p c ^ 2 ∧
    2*n*p.u-(n+2*M) ≤ range n M p c ^ 2 := by
  have a : 2*n*p.u ≤ range n M p c ^ 2 := by
    rw [sq]; apply Nat.mul_le_mul <;> unfold range <;> omega
  refine ⟨?_,?_,a,(Nat.sub_le ..).trans a⟩ <;>
    rw [sq] <;> apply Nat.mul_le_mul <;> unfold range <;> omega

def walk (n M : ℕ) : Tape → Counts → List PackedHistory.Batch × ℕ
  | [],_ => ([],4)
  | (p,y)::l,c =>
    let f := fixed n M y
    let z := walk n M l (f.advance p c)
    (f.visit p (c.side y) z.1,128*divCost ((range n M p c)^2)+z.2)

theorem walk_eq (a : Config) (ps : List Pair) (c : Counts) :
    (walk a.n a.M (ps.map fun p => (p,a.chooseZ p)) c).1 = a.batches ps c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,walk,Config.batches]
    rw [ih]
    rfl

def replay (n j M : ℕ) (s : ℕ) :=
  walk n M (cache n j).rows.reverse ⟨s,0,0⟩

theorem replay_eq (hn : 513 ≤ n) (hm : M^2 ≤ n) (j s : ℕ) :
    let z := IntegerChoice.policy j n n M
    let a := Adaptive.cfg n z
    (replay n j M s).1 = (a.runTrace (by change 257 ≤ n;omega) (z.hm n)
      s (firstRanks (a.run s))).lists.flatten := by
  intro z a
  rw [Config.run_eq]
  unfold replay
  rw [tagged,← List.map_reverse]
  unfold Config.run Config.route
  rw [SharpGains.itinerary_eq]
  have e : a = (⟨n,M,IntegerChoice.binary j n n⟩ : Config) := by
    simp [a,z,Adaptive.cfg,IntegerChoice.policy,hm]
  rw [e]
  exact walk_eq ⟨n,M,IntegerChoice.binary j n n⟩ (ActualGains.pairs n).reverse ⟨s,0,0⟩

end ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
