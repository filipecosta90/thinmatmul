import HistoryScheduleBlocks
/-!
Every appendix stage sees its own prefix as a passive type. The recursive
dependent product below contains each of the schedules in that order.
The accounting permits recalculating the original history at every step:
`lookup` covers the initial query and we charge each intervening cut.
-/
set_option maxHeartbeats 800000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost
open IntegralAlgebra
open PackedHistory (History Batch)
open PackedBranch (batches Job)
open SingleRun (ranks)
variable {A : Type} {l r : List Batch} {bs : List (List Job)}

/-- A cut examines one job at a time and returns two references. -/
def partition : (l : List Batch) → History (l++r) → Invoice (History l × History r)
  | [],x => ⟨((),x),4⟩
  | _::l,(i,x) =>
    let q := partition l x
    ⟨((i,q.value.1),q.value.2),q.bits+8⟩

theorem partition_eq (x : History (l++r)) :
    (partition (r:=r) l x).value = PackedBranch.cut r l x ∧
    (partition (r:=r) l x).bits = 8*l.length+4 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons b l ih =>
    obtain ⟨i,x⟩ := x
    simp only [partition,PackedBranch.cut,(ih x).1,(ih x).2,List.length_cons]
    simp; ring

def Tables : (bs : List (List Job)) → {A : Type} → (A → History (batches bs)) → Type
  | [],_,_ => Unit
  | js::bs,_,p =>
    let hd := first (l:=js.map Job.batch) (r:=batches bs) p
    let tl := last (l:=js.map Job.batch) (r:=batches bs) p
    Schedule (More hd) × Tables bs tl

/-- Schedules used by the original recursion. -/
def reference : (bs : List (List Job)) → {A : Type} → [DecidableEq A] →
    Schedule A → (p : A → History (batches bs)) → Tables bs p
  | [],_,_,_,_ => ()
  | js::bs,_,_,sa,p =>
    let hd := first (l:=js.map Job.batch) (r:=batches bs) p
    let tl := last (l:=js.map Job.batch) (r:=batches bs) p
    let u := collect (more hd sa)
    (u,reference bs u tl)

def generate : (bs : List (List Job)) → {A : Type} → Schedule A →
    (p : A → History (batches bs)) → ℕ → Invoice (Tables bs p)
  | [],_,_,_,_ => ⟨(),2⟩
  | js::bs,_,sa,p,lookup =>
    let hd := first (l:=js.map Job.batch) (r:=batches bs) p
    let tl := last (l:=js.map Job.batch) (r:=batches bs) p
    let fee := lookup + 12*(js.length+1)
    let s := assemble hd fee sa
    let t := generate bs s.value tl fee
    ⟨(s.value,t.value),s.bits+t.bits+12*(js.length+1)⟩

theorem generate_eq [DecidableEq A] (sa : Schedule A) (nd : sa.entries.Nodup)
    (p : A → History (batches bs)) (lookup : ℕ) :
    (generate bs sa p lookup).value = reference bs sa p := by
  induction bs generalizing A lookup with
  | nil => rfl
  | cons js bs ih =>
    rw [generate,reference]
    dsimp only
    rw [assemble_next _ _ sa nd,ih _ (collect_nd _)]

theorem split_bound (p : A → History l) (sa : Schedule A) :
    (more p sa).size * ranks r ≤ sa.size * ranks (l++r) := by
  rw [show ranks (l++r) = ranks l * ranks r by simp [ranks],← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (more_size ..)

theorem head_bound (_p : A → History l) (sa : Schedule A) :
    sa.size * ranks l ≤ sa.size * ranks (l++r) := by
  rw [show ranks (l++r) = ranks l * ranks r by simp [ranks]]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (ranks_pos _))

def lengthFee (bs : List (List Job)) := 12*((batches bs).length+bs.length)

theorem lengthFee_cons (js : List Job) (bs : List (List Job)) :
    lengthFee (js::bs) = 12*(js.length+1) + lengthFee bs := by
  simp only [lengthFee,batches,List.flatMap_cons,List.length_cons,List.length_append,
    List.length_map]
  omega

theorem height_append (l r : List Batch) : height (l++r) + 1 = height l + height r := by
  simp only [height,mass,List.map_append,List.sum_append,List.length_append]; omega

theorem rate_mono {h H u U : ℕ} (a : h ≤ H) (b : u ≤ U) :
    rate h u ≤ rate H U :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ a)
    (Nat.pow_le_pow_left (by omega) _)) b) _

theorem generate_bound (sa : Schedule A) (p : A → History (batches bs)) (lookup : ℕ)
    {H Q U : ℕ}
    (lev : height (batches bs) ≤ H) (room : sa.size * ranks (batches bs) ≤ Q)
    (calls : lookup + lengthFee bs ≤ U) :
    (generate bs sa p lookup).bits ≤ 2 + lengthFee bs + bs.length * (2 + Q * rate H U) := by
  induction bs generalizing A lookup with
  | nil => simp [generate,lengthFee,batches]
  | cons js bs ih =>
    let l := js.map Job.batch
    let r := batches bs
    let hd := first (l:=l) (r:=r) p
    let tl := last (l:=l) (r:=r) p
    let fee := lookup + 12*(js.length+1)
    let s := assemble hd fee sa
    change height (l++r) ≤ H at lev
    change sa.size * ranks (l++r) ≤ Q at room
    rw [lengthFee_cons] at calls
    have h := height_append l r
    have h₁ : 1 ≤ height l := Nat.succ_pos _
    have h₂ : 1 ≤ height r := Nat.succ_pos _
    have lo : fee + lengthFee bs ≤ U := by unfold fee;omega
    have a : s.value.size * ranks r ≤ Q := by
      dsimp only [s]
      rw [assemble_more]
      exact (split_bound ..).trans room
    have b := ih s.value tl fee (show height r ≤ H by omega) a lo
    have c : s.bits ≤ 2 + Q * rate H U := (assemble_cost hd fee sa).trans
      (Nat.add_le_add_left (Nat.mul_le_mul ((head_bound hd sa).trans room)
        (rate_mono (by omega) (by omega))) _)
    rw [generate,lengthFee_cons,List.length_cons,Nat.succ_mul bs.length]
    change s.bits + (generate bs s.value tl fee).bits + 12 * (js.length+1) ≤ _
    omega

theorem generate_cost (sa : Schedule A) (p : A → History (batches bs)) (lookup : ℕ) :
    (generate bs sa p lookup).bits ≤ 2 + lengthFee bs + bs.length *
      (2 + sa.size * ranks (batches bs) * rate (height (batches bs)) (lookup+lengthFee bs)) :=
  generate_bound sa p lookup le_rfl le_rfl le_rfl

end ThinMatmul.ChainRows.Prefix.HistoryCost
