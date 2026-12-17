import RamExpand
import StraightUniversal
/-! A first-order program on three append-only arrays, with register
zero and references to input or previously written positions. The
mathematical wire type disappears entirely before evaluation. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section


abbrev Port := Wire ℕ
abbrev Line := Gate ℕ

def number (s : Schedule I) (cap : ℕ) : Wire I → Port
  | none => none
  | some (.inl i) => some (.inl (s.entries.idxOf i))
  | some (.inr j) => if j < cap then some (.inr j) else none

def line (s : Schedule I) (cap : ℕ) (g : Gate I) : Line :=
  (g.1,number s cap g.2.1,number s cap g.2.2)

def addresses (s : Schedule I) (x : I → A) (l : List (Digit A)) :=
  s.entries.map (fun i => load 1 (x i) l)

def port (input work : List ℕ) : Port → ℕ
  | none => 0
  | some (.inl i) => lookup input i
  | some (.inr j) => lookup work j

def runLine (W : ℕ) (p : Chip C) (r : ROM) (input work : List ℕ) (f : Line) :=
  work ++ [(p.add f.1).eval W r (port input work f.2.1) (port input work f.2.2)]

theorem port_read (s : Schedule I) (x : I → A) (l : List (Digit A))
    (v : List A) (enough : v.length ≤ n) (w : Wire I) :
    port (addresses s x l) (v.map (fun z => load 1 z l)) (number s n w) =
    load 1 (read x v w) l := by
  rcases w with _ | (i|j)
  · simp [number,port,Straight.read]
  · rw [number,port,lookup,addresses,List.getElem?_map,List.getElem?_idxOf (s.covers _)]
    rfl
  · by_cases bound : j < n
    · rw [number,ite_eq_left bound,port,lookup,List.getElem?_map,Straight.read]
      cases v[j]? <;> simp
    simp only [number,bound,↓reduceIte,port,Straight.read,List.getElem?_eq_none (by omega : v.length ≤ j)]
    simp

variable (D : Instance l) (good : p.Correct W h l)
include good

theorem lines_run (s : Schedule I) (x : I → A) (work : List A)
    (fs : List (Gate I)) (hi : work.length+fs.length ≤ n) :
    (fs.map (line s n)).foldl
      (runLine W p (p.init.setup W h D.input) (addresses s x l))
      (work.map (fun z => load 1 z l)) =
    (fs.foldl (step x) work).map (fun z => load 1 z l) := by
  induction fs generalizing work with
  | nil => rfl
  | cons f fs ih =>
    rw [List.length_cons] at hi
    have e : work.length ≤ n := by omega
    have ok := (good D).2.2.1
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    refine Eq.trans ?_ (ih (step x work f) (by simp [step];omega))
    congr 1
    simp only [runLine,line,port_read s x l work e,ok,step,List.map_append,List.map_cons,List.map_nil]

omit good in
theorem step_length (x : I → A) (v : List A) (g : List (Gate I)) :
    (g.foldl (step x) v).length = v.length + g.length := by
  induction g generalizing v with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons,ih];simp [step];omega

def runSource (W : ℕ) (p : Chip C) (r : ROM) (input : List ℕ) (fs : List Line) :=
  fs.foldl (runLine W p r input) []

def taps (s : Schedule I) (P : Straight.Add I O) := P.gates.map (line s P.gates.length)

def outputs (s : Schedule I) (P : Straight.Add I O) (o : O) :=
  number s P.gates.length (P.out o)

theorem linear_port (s : Schedule I) (x : I → A) (P : Straight.Add I O) (i : O) :
    port (addresses s x l) (runSource W p (p.init.setup W h D.input)
        (addresses s x l) (taps s P)) (outputs s P i) = load 1 (P.eval x i) l := by
  have ok := lines_run D good s x [] P.gates (n:=P.gates.length) (by simp)
  unfold runSource taps
  rw [show [] = ([] : List A).map (fun z => load 1 z l) from rfl,ok]
  exact port_read s x l _ (by rw [step_length];simp) _

structure Program where
  X : List Line
  Y : List Line
  middle : List (Port × Port)
  Z : List Line
  send : List Port

def lower (s : Schedule I) (t : Schedule J) (r : Schedule O) (Q : Bilinear I J O) : Program :=
  ⟨taps s Q.x,taps t Q.y,Q.wires.entries.map (fun i => (outputs s Q.x i,outputs t Q.y i)),
    taps Q.wires Q.z,r.entries.map (outputs Q.wires Q.z)⟩

def Program.work (p : Program) := p.X.length + p.Y.length + p.middle.length + p.Z.length

omit good in
theorem work_lower (s : Schedule I) (t : Schedule J) (r : Schedule O) (Q : Bilinear I J O) :
    (lower s t r Q).work = Q.work := by
  simp [lower,taps,Program.work,Bilinear.work,Bilinear.products,Schedule.size]

def Program.run (F : Program) (p : Chip C) (W h : ℕ) (T X Y : List ℕ) :=
  let r := p.init.setup W h T
  let a := runSource W p r X F.X
  let b := runSource W p r Y F.Y
  let m := F.middle.map (fun g => p.mul.eval W r (port X a g.1) (port Y b g.2))
  let c := runSource W p r m F.Z
  F.send.map (port m c)

def bi (μ : A →+ A →+ A) : Universal.Biadditive A A A :=
  ⟨fun a b => μ a b,fun a b c => by simp,fun a b c => by simp⟩

theorem lower_correct (s : Schedule I) (t : Schedule J) (r : Schedule O)
    (Q : Bilinear I J O) (x : I → A) (y : J → A) :
    (lower s t r Q).run p W h D.input (addresses s x l) (addresses t y l) =
      addresses r (Q.eval (bi D.op) x y) l := by
  let v := fun i => D.op (Q.x.eval x i) (Q.y.eval y i)
  let T := p.init.setup W h D.input
  let X := addresses s x l
  let Y := addresses t y l
  let middle := fun i =>
    p.mul.eval W T (port X (runSource W p T X (taps s Q.x)) (outputs s Q.x i))
      (port Y (runSource W p T Y (taps t Q.y)) (outputs t Q.y i))
  have eq : Q.wires.entries.map middle = addresses Q.wires v l := by
    apply List.map_congr_left
    intro i _
    exact (congrArg₂ (p.mul.eval W T) (linear_port D good s x Q.x i)
      (linear_port D good t y Q.y i)).trans ((good D).2.2.2 _ _)
  dsimp only [Program.run,lower]
  simp only [List.map_map]
  change r.entries.map
      (port (Q.wires.entries.map middle)
        (runSource W p T (Q.wires.entries.map middle) (taps Q.wires Q.z)) ∘ outputs Q.wires Q.z) = _
  rw [eq]
  exact List.map_congr_left fun i _ => linear_port D good _ _ _ i

end
end ThinMatmul.WordRAM
