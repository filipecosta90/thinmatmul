import RamTile

/-! Dispatch a numeric template on arrays. Every emitted register
is a vector of words, and each addition is one contiguous loop. -/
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

open PackedRam (rowOrder adjacent left matrix)
open Copies (major minor combine join_split)
variable {d e f : ℕ}


abbrev Array2 := List (List ℕ)

def sourceAt (n : ℕ) (input regs : Array2) : Port → List ℕ
  | none => List.replicate n 0
  | some (.inl i) => fetchRow n input i
  | some (.inr j) => fetchRow n regs j

def vectorStep (W : ℕ) (p : Chip C) (r : ROM) (n : ℕ) (input regs : Array2) (f : Line) :=
  regs ++ [List.zipWith ((p.add f.1).eval W r)
    (sourceAt n input regs f.2.1) (sourceAt n input regs f.2.2)]

def dispatch (W : ℕ) (p : Chip C) (r : ROM) (n : ℕ) (input : Array2) (fs : List Line) :=
  fs.foldl (vectorStep W p r n input) []

theorem vector_zero (l : List (Digit A)) (d e : ℕ) :
    encoded l (0 : Grid d e → A) = List.replicate (d*e) 0 := by
  have h : (row d e).entries.length = d*e := by
    change (row d e).size = _
    simp [row]
  simp [encoded,addresses,h]

theorem vector_port (s : Schedule I) (x : I → Grid d e → A) (l : List (Digit A))
    (v : List (Grid d e → A)) (enough : v.length ≤ n) (w : Wire I) :
    sourceAt (d*e) (arranged l x s) (v.map (encoded l)) (number s n w) =
    encoded l (Straight.read x v w) := by
  rcases w with _ | (i|j)
  · exact (vector_zero ..).symm
  · rw [number,sourceAt,fetchRow,arranged,List.getElem?_map,List.getElem?_idxOf (s.covers _)]
    rfl
  · by_cases bound : j < n
    · rw [number,ite_eq_left bound,sourceAt,fetchRow,List.getElem?_map,Straight.read]
      cases v[j]? <;> simp [vector_zero]
    simp only [number,bound,↓reduceIte,sourceAt,Straight.read,
      List.getElem?_eq_none (by omega : v.length ≤ j)]
    simp [vector_zero]

theorem zip_on {L M U : Type} (f : L → M → U) (x : I → L) (y : I → M) (s : List I) :
    List.zipWith f (s.map x) (s.map y) = s.map (fun i => f (x i) (y i)) := by
  induction s <;> simp [*]

variable (D : Instance l) (good : p.Correct W h l)
include good

theorem vector_add (x y : Grid d e → A) (u : Bool) :
    List.zipWith ((p.add u).eval W (p.init.setup W h D.input)) (encoded l x) (encoded l y) =
      encoded l (if u then x-y else x+y) := by
  unfold encoded addresses
  rw [zip_on]
  apply List.map_congr_left
  intro i _
  rw [(good D).2.2.1]
  cases u <;> rfl

theorem dispatch_run (s : Schedule I) (x : I → Grid d e → A)
    (work : List (Grid d e → A)) (fs : List (Gate I)) (hi : work.length+fs.length ≤ n) :
    (fs.map (line s n)).foldl
      (vectorStep W p (p.init.setup W h D.input) (d*e) (arranged l x s))
        (work.map (encoded l)) =
    (fs.foldl (step x) work).map (encoded l) := by
  induction fs generalizing work with
  | nil => rfl
  | cons f fs ih =>
    rw [List.length_cons] at hi
    have z : work.length ≤ n := by omega
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    refine Eq.trans ?_ (ih (step x work f) (by simp [step];omega))
    congr 1
    simp only [vectorStep,line,vector_port s x l work z,vector_add D good,step,
      List.map_append,List.map_cons,List.map_nil]

theorem read_dispatch (s : Schedule I) (x : I → Grid d e → A)
    (P : Straight.Add I O) (i : O) :
    sourceAt (d*e) (arranged l x s) (dispatch W p (p.init.setup W h D.input)
      (d*e) (arranged l x s) (taps s P)) (outputs s P i) =
      encoded l (P.eval x i) := by
  have ok := dispatch_run D good s x [] P.gates (n:=P.gates.length) (by simp)
  unfold dispatch taps
  rw [show [] = ([] : List (Grid d e → A)).map (encoded l) from rfl,ok]
  exact vector_port s x l _ (by rw [step_length];simp) _

abbrev Subroutine := List ℕ → List ℕ → List ℕ

def Program.tile (F : Program) (p : Chip C) (W : ℕ) (r : ROM) (a b c d e f : ℕ)
    (inner : Subroutine) (X Y : List ℕ) :=
  let x := partition a b d e X
  let y := partition b c e f Y
  let u := dispatch W p r (d*e) x F.X
  let v := dispatch W p r (e*f) y F.Y
  let prod := F.middle.map (fun z =>
    inner (sourceAt (d*e) x u z.1) (sourceAt (e*f) y v z.2))
  let w := dispatch W p r (d*f) prod F.Z
  merge a c d f (F.send.map (sourceAt (d*f) prod w))

def Subroutine.Computes (r : Subroutine) (D : Instance l) (a b c : ℕ) :=
  ∀ (x : Grid a b → A) (y : Grid b c → A),
    r (encoded l x) (encoded l y) = encoded l (matrix (bi D.op) x y)

set_option maxHeartbeats 600000 in
theorem tile_correct (hd : 0 < d) (hf : 0 < f) (Q : MM a b c) (ok : Q.Correct)
    (inner : Subroutine) (hi : inner.Computes D d e f) :
    Subroutine.Computes ((machine Q).tile p W (p.init.setup W h D.input) a b c d e f inner) D
      (a*d) (b*e) (c*f) := by
  intro x y
  have z := block_product ok hd hf D.op x y
  rw [← z]
  unfold Program.tile
  rw [partition_encoded,partition_encoded]
  dsimp only [machine,lower]
  unfold Subroutine.Computes at hi
  simp only [List.map_map,Function.comp_def,read_dispatch D good,hi]
  let v := fun i => matrix (bi D.op)
    (Q.x.eval (splitMatrix x) i) (Q.y.eval (splitMatrix y) i)
  let U := arranged l v Q.wires
  let r := p.init.setup W h D.input
  change merge a c d f ((row a c).entries.map
    (fun i => sourceAt (d*f) U (dispatch W p r (d*f) U (taps Q.wires Q.z))
      (outputs Q.wires Q.z i))) = _
  rw [← merge_arranged]
  apply congrArg (merge a c d f)
  exact List.map_congr_left fun i _ => read_dispatch D good Q.wires v Q.z i

end
end ThinMatmul.WordRAM
