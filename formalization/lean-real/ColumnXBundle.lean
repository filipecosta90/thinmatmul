import RootLinear
import InitialHeights

/-! One short list of prime powers, with a passive index and the
reserved copy index. Any pair of input and output injections into
the same array is allowed. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

abbrev Axis (hm : 0 < m) := SpareCopies.Factor (K hm)
def volume (l : List (Axis hm)) := (l.map fun a => a.rows.size).prod

/-- The proof only uses actual prime-power matrices at the leaves. -/
def Good (n : ℕ) (l : List (Axis hm)) :=
  ∀ a ∈ l, ∃ p : Part m, p.size ≤ width n ∧ a = (digit hm p).factor

variable (l : List (Axis hm))

def rows : (l : List (Axis hm)) → Schedule (coords l)
  | [] => ⟨[()],fun _ => List.mem_cons_self⟩
  | a::l => a.rows.pair (rows l)

theorem row_count : (rows l).size = volume l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact (Schedule.size_pair a.rows (rows l)).trans (congrArg (a.rows.size * ·) ih)

theorem Good.distinct {l : List (Axis hm)} (q : Good n l) (a : Axis hm) (ha : a ∈ l) :
    a.rows.entries.Nodup := by
  obtain ⟨p,_,rfl⟩ := q a ha
  exact List.nodup_finRange _

theorem row_nd (q : Good n l) : (rows l).entries.Nodup := by
  induction l with
  | nil => exact List.nodup_singleton _
  | cons a l ih =>
    exact Dense.distinct_pair _ _ (q.distinct _ List.mem_cons_self)
      (ih (fun _ h => q _ (List.mem_cons_of_mem _ h)))

def numbering (q : Good n l) : coords l ≃ Fin (volume l) := by
  classical
  letI := Fintype.ofList (rows l).entries (rows l).covers
  refine Fintype.equivFinOfCardEq ?_
  have e : Finset.univ = (rows l).entries.toFinset := Finset.ext fun i =>
    ⟨fun _ => List.mem_toFinset.mpr ((rows l).covers i),fun _ => Finset.mem_univ _⟩
  rw [Fintype.card,e,List.toFinset_card_of_nodup (row_nd l q)]
  exact row_count l

def support (q : Good n l) : Support l (width n) where
  eq _ _ := Classical.typeDecidableEq _
  size a ha := by
    obtain ⟨p,hp,rfl⟩ := q a ha
    simpa only [digit,Fourier.Digit.factor,Fourier.factor,Schedule.size_fin] using hp

theorem integral (q : Good n l) : Initial.Integral hm l := by
  intro a ha
  obtain ⟨p,_,rfl⟩ := q a ha
  exact ⟨lift hm p⟩

theorem controlled (q : Good n l) : ∀ a ∈ l, Initial.Controlled hm (radius n) a := by
  intro a ha
  obtain ⟨p,_,rfl⟩ := q a ha
  exact Initial.controlled hm _ p

variable (hn : 513 ≤ n) (hu : D ≤ n^5) (q : Good n l)
    (fit : l.length ≤ D*ell n^2)

include hn hu fit in
theorem few : l.length ≤ n^6 := by
  have a := BlockVariance.logarithm hn
  exact fit.trans ((Nat.mul_le_mul hu (by omega : ell n^2 ≤ n)).trans_eq (pow_succ n 5).symm)

include hn fit in
theorem room : SpareCopies.digits l ≤ reserve n D := by
  rw [digits_eq]
  exact fit.trans (Nat.mul_le_mul_left _ (BlockVariance.parameters hn).2.1)

def segment :
    Graded hm n D 7 (width n) (Layout.cellSchedule (radius n) l) :=
  let ok := Initial.valid (h:=radius n) l (support l q) (integral l q) (Population.ell_pos n)
  ⟨_,_,ok.1,by simpa only [raw,List.length_map] using ok.2.1,Initial.grades l (support l q) (Population.ell_pos n)
    ((few l hn hu fit).trans (Nat.pow_le_pow_right (by omega) (by decide))) fit⟩

theorem segment_small (small : m ≤ 2^SmoothOrders.commonBits n) :
    (segment l hn hu q fit).Small (n^29) := by
  intro f hf
  have lim := Initial.edge_bound (t:=0) hn hu (by simp)
  rw [max_eq_left (Nat.zero_le _)] at lim
  exact Initial.enlarge (Initial.compiled (radius n) _
    (Initial.program _ _ _ _ (controlled l q)) small f hf) lim



def suffix (n D : ℕ) := (radius n)^(reserve n D - SpareCopies.digits l)
abbrev Slot (n D b : ℕ) := Fin b × Fin (suffix l n D) × cells (radius n+1) l
def slots (n D b : ℕ) :=
  Parallel.copies b (Parallel.copies (suffix l n D) (Layout.cellSchedule (radius n) l))

include q in
theorem slots_nd (D b : ℕ) : (slots l n D b).entries.Nodup :=
  Parallel.distinct _ _ (Parallel.distinct _ _ (Initial.uniqueCells _ l q.distinct))

theorem space (h : ℕ) : Layer.space h l = (h+1)^l.length * volume l := by
  induction l with
  | nil => simp [Layer.space,volume]
  | cons a l ih =>
    rw [Layer.space,ih,List.length_cons,pow_succ]
    simp only [volume,List.map_cons,List.prod_cons]
    ring

def padded (n D : ℕ) := (radius n+1)^(reserve n D)

include hn fit in
theorem slots_size (b : ℕ) :
    (slots l n D b).size ≤ b * padded n D * volume l := by
  have h := room l hn fit
  rw [digits_eq] at h
  simp only [slots,Parallel.copies,Schedule.size_pair,Schedule.size_fin,Layout.cell_size,space,
    suffix,digits_eq]
  rw [Nat.mul_assoc b]
  apply Nat.mul_le_mul_left
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans_eq
    (by rw [← pow_add,Nat.sub_add_cancel h];rfl)

abbrev Address (B : Type) (n D : ℕ) := B × Fin (reserved n D) × coords l

variable (e : B ≃ Fin b) (src dst : Address l B n D ↪ Fin N)

def encode (a : Address l B n D) :
    Fin b × Fin (suffix l n D) × addresses (radius n) (SpareCopies.digits l) × coords l :=
  let z := stripe (Nat.two_pow_pos (12*ell n)) (room l hn fit) a.2.1
  (e a.1,z.1,z.2,a.2.2)

theorem encode_inj : Function.Injective (encode l hn fit e) := by
  intro x y eq
  have a := congrArg Prod.fst eq
  have p := congrArg (fun z => z.2.1) eq
  have q := congrArg (fun z => z.2.2.1) eq
  have z := congrArg (fun z => z.2.2.2) eq
  exact Prod.ext (e.injective a) (Prod.ext (PackedFourier.X.stripe_inj
    (Nat.two_pow_pos (12*ell n)) (room l hn fit) (Prod.ext p q)) z)

def input (y : Slot l n D b) : Option (Fin N) :=
  (Initial.unpad (radius n) l y.2.2).bind fun z =>
    (Initial.lookup (encode l hn fit e) (y.1,y.2.1,SpareCopies.unpack (radius n) l z)).map src

def port (a : Address l B n D) : Slot l n D b :=
  let z := encode l hn fit e a
  (z.1,z.2.1,position (radius n+1) l (widen (radius n) _ z.2.2.1) a.2.2)

def output (y : Fin N) : Option (Slot l n D b) :=
  (Initial.lookup dst y).map (port l hn fit e)

theorem lookup_image (f : S → T) (inj : Function.Injective f) (x : S) :
    Initial.lookup f (f x) = some x := by
  rw [Initial.lookup]
  split
  · rename_i h
    exact congrArg some (inj h.choose_spec)
  · rename_i h
    exact (h ⟨x,rfl⟩).elim

theorem output_port (a : Address l B n D) :
    output l hn fit e dst (dst a) = some (port l hn fit e a) := by
  rw [output,lookup_image _ dst.injective]
  rfl


def load (v : Fin N → K hm) (r : Fin b) (p : Fin (suffix l n D)) (z : cells (radius n) l) :=
  ((Initial.lookup (encode l hn fit e)
    (r,p,SpareCopies.unpack (radius n) l z)).map src).elim 0 v

theorem load_eq (v : Fin N → K hm) (r : Fin b) (p : Fin (suffix l n D)) :
    (fun y => (input l hn fit e src (r,p,y)).elim 0 v) =
      axes (padding (radius n)) l (load l hn fit e src v r p) := by
  funext y
  refine Eq.trans ?_ (Initial.unpad_correct (radius n) l _ y)
  unfold input
  dsimp only
  cases Initial.unpad (radius n) l y <;> rfl

theorem load_copy (v : Fin N → K hm) (r : B) (j : Fin (reserved n D)) :
    let z := stripe (Nat.two_pow_pos (12*ell n)) (room l hn fit) j
    readCopy (radius n) l z.2 (load l hn fit e src v (e r) z.1) =
      fun x => v (src (r,j,x)) := by
  intro z
  funext x
  simp only [readCopy,Function.comp_apply,load]
  erw [unpack_position]
  change ((Initial.lookup (encode l hn fit e) (encode l hn fit e (r,j,x))).map src).elim 0 v = _
  rw [lookup_image _ (encode_inj l hn fit e)]
  rfl

variable (enough : b * padded n D * volume l ≤ N)

def placement : Layout (Slot l n D b) (Fin N) := by
  classical
  exact Layout.ofSchedule (slots l n D b) ((slots_size l hn fit b).trans enough)

abbrev Program (hm : 0<m) (n D N : ℕ) :=
  Graded hm n D 7 (width n) (Schedule.fin N)

def job : Program hm n D N :=
  (((segment l hn hu q fit).copies (suffix l n D)).copies b).stage
    (placement l hn fit enough) (slots_nd l q D b) (List.nodup_finRange _)
    (input l hn fit e src) (output l hn fit e dst)

theorem job_run (v : Fin N → K hm) (r : B) (j : Fin (reserved n D)) (x : coords l) :
    Layer.run (raw (job l hn hu q fit e src dst enough).fs) v (dst (r,j,x)) =
    tensor l (fun i => v (src (r,j,i))) x := by
  unfold job
  erw [Graded.action,output_port]
  let z := stripe (Nat.two_pow_pos (12*ell n)) (room l hn fit) j
  let k := position (radius n+1) l (widen (radius n) _ z.2) x
  change Layer.run (raw (Parallel.repeatSteps _ (Parallel.repeatSteps _ _))) _ (e r,z.1,k) = _
  erw [Parallel.eval,Parallel.eval]
  change Layer.run (raw (Initial.steps hm (radius n) l (support l q)))
    (fun y => (input l hn fit e src (e r,z.1,y)).elim 0 v) k = _
  erw [load_eq l hn fit e src v (e r) z.1,Initial.correct l _ (integral l q)]
  let u := load l hn fit e src v (e r) z.1
  exact (congrFun ((independent_copies l u).1 z.2) x).trans
    (congrArg (fun a => tensor l a x) (load_copy l hn fit e src v r j))

theorem job_cost (small : m ≤ 2^SmoothOrders.commonBits n) :
    let y := job l hn hu q fit e src dst enough
    y.fs.length = 6*l.length+4 ∧ exponent y.fs = (6*l.length+2)*radius n ∧
    budget y.bs = 8*ell n+2 ∧ y.Small (n^29) := by
  dsimp only [job]
  let x := segment l hn hu q fit
  have a := Graded.charges ((x.copies (suffix l n D)).copies b)
    (placement l hn fit enough) (slots_nd l q D b) (t:=Schedule.fin N) (List.nodup_finRange _)
    (input l hn fit e src) (output l hn fit e dst)
  refine ⟨a.1.trans ?_,a.2.1.trans ?_,a.2.2.trans ?_,
    ((segment_small l hn hu q fit small).copies _).copies _ |>.stage _ _ _ _ _⟩
  · simp only [x,Graded.copies,Parallel.repeatSteps,List.length_map,segment,(Initial.depth ..).1]
  · simp only [x,Graded.copies,Parallel.power,segment,(Initial.depth ..).2]
  · simp only [x,Graded.copies,budget,List.map_map,Function.comp_def,Graded.copyBand,segment]
    exact congrArg (· + 2) (Initial.valid (h:=radius n) l _ (integral l q)
      (Population.ell_pos n)).2.2

end
end ThinMatmul.IntegralAlgebra.ColumnX
