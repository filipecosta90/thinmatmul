import WindowRecordRadix

/-! Meter the search for an old copy's class and ordinal. The two
coordinates are compared together. Constructing the short ordinary
list is charged anew on each query, including an attempted pivot
lookup at every copy. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch.Parallel (identify classify)
open ReaderSwap (a0 a1 p Copy Digit ordinaryList pivotList allCopies)
variable {s : Bool} {k D : ℕ}

def search (x : Copy s k) : List (Copy s k) → ℕ × ℕ
  | [] => (0,1)
  | y::ys =>
    if x = y then (0,4)
    else let a := search x ys; (a.1+1,a.2+5)

theorem search_ok (x : Copy s k) (l : List (Copy s k)) :
    (search x l).1 = l.idxOf x ∧ (search x l).2 ≤ l.length*5+1 := by
  induction l with
  | nil => simp [search]
  | cons y l ih =>
    by_cases e : x = y
    · subst y
      simp [search]; omega
    · simp [search,e,Ne.symm e,ih.1]
      omega

def dropPivots (ps : List (Copy s k)) : List (Copy s k) → List (Copy s k) × ℕ
  | [] => ([],1)
  | x::xs =>
    let a := search x ps
    let b := dropPivots ps xs
    ((if a.1 < ps.length then b.1 else x::b.1),a.2+b.2+ps.length+5)

theorem dropPivots_ok (ps xs : List (Copy s k)) :
    (dropPivots ps xs).1 = xs.filter (fun x => !decide (x ∈ ps)) ∧
    (dropPivots ps xs).2 ≤ xs.length*(ps.length*6+6)+1 := by
  induction xs with
  | nil => simp [dropPivots]
  | cons x xs ih =>
    have h := search_ok x ps
    have eq : (search x ps).1 < ps.length ↔ x ∈ ps := by
      rw [h.1,List.idxOf_lt_length_iff]
    constructor
    · by_cases hit : x ∈ ps <;> simp [dropPivots,eq,hit,ih.1]
    · simp only [dropPivots,List.length_cons,Nat.succ_mul]
      omega

def classifyAt (hk : 0 < k) (x : Copy s k) : (Bool × ℕ) × ℕ :=
  let ps := pivotList s hk
  let xs := allCopies s k
  let os := dropPivots ps xs
  let a := search x os.1
  let b := search x ps
  let setup := 16*(ps.length + xs.length + 1)
  ((if a.1 < os.1.length then (false,a.1) else (true,b.1)),
    setup+os.2+a.2+b.2+os.1.length+8)

def untag (d : Digit s k) := (d.1,d.2.val)

theorem class_eq (hk : 0 < k) (x : Copy s k) :
    (classifyAt hk x).1 = untag (identify hk x) := by
  have o : (dropPivots (pivotList s hk) (allCopies s k)).1 = ordinaryList s hk :=
    (dropPivots_ok ..).1
  simp only [classifyAt,o,(search_ok _ _).1,List.idxOf_lt_length_iff]
  unfold identify classify
  split <;> rfl

def classFee (D : ℕ) :=
  16*(D+D+1)+(D*(D*6+6)+1)+(D*5+1)+(D*5+1)+D+8

theorem class_le (hk : 0 < k) (x : Copy s k) (cover : (k+1)*p s k ≤ D) :
    (classifyAt hk x).2 ≤ classFee D := by
  let ps := pivotList s hk
  let xs := allCopies s k
  let os := dropPivots ps xs
  have size : a0 s k + a1 s k ≤ D :=
    (ReaderSwap.sizes s k).le.trans ((mul_comm _ _).le.trans cover)
  have small : ps.length ≤ D := by simp only [ps,pivotList,List.length_map,List.length_finRange]; omega
  have wide : xs.length ≤ D := by
    simpa only [xs,allCopies,PackedDigit.cross_length,List.length_finRange] using cover
  have drop : os.1 = ordinaryList s hk := (dropPivots_ok ..).1
  have cut : os.1.length ≤ D := by rw [drop,ReaderSwap.ordinary_length]; omega
  have q : os.2 ≤ D*(D*6+6)+1 := (dropPivots_ok ps xs).2.trans (by gcongr)
  have a := (search_ok x os.1).2
  have b := (search_ok x ps).2
  change 16*(ps.length+xs.length+1)+os.2+(search x os.1).2+(search x ps).2+os.1.length+8 ≤ _
  unfold classFee
  omega

def tag (hk : 0 < k) (x : Copy s k) : Digit s k × ℕ :=
  let a := classifyAt hk x
  have h : a.1.2 < ReaderSwap.width s a.1.1 k := by
    dsimp only [a]
    rw [class_eq]
    exact (identify hk x).2.isLt
  (⟨a.1.1,⟨a.1.2,h⟩⟩,a.2)

theorem tag_eq (hk : 0 < k) (x : Copy s k) :
    (tag hk x).1 = identify hk x := by
  have inj : Function.Injective (@untag s k) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact congrArg (Sigma.mk a) (Fin.ext h)
  exact inj (class_eq hk x)

end ThinMatmul.IntegralAlgebra.Recover.Radix
