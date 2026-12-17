import LiveExtent

/-! An explicit address vector for every injection of a clock flow.
List order is preorder on the increasing exchange ranks. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open PackedHistory (Rank)
variable {m n d s H : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}

def sendList (p : Relabel V W) (i : Fin 3) : List ℕ :=
  List.ofFn (fun r => (p.send i r).val)

theorem read_send (p : Relabel V W) (i : Fin 3) (r : Fin (W i)) :
    (sendList p i)[r.val]? = some (p.send i r).val := by
  simp [sendList,r.isLt]

theorem read_length (p : Relabel V W) (i : Fin 3) :
    (sendList p i).length = W i ∧ W i ≤ V i := by
  refine ⟨List.length_ofFn,?_⟩
  simpa using Fintype.card_le_of_injective _ (p.inj i)

private theorem mono {k : ℕ} (x y : Fin k → ℕ) (h : ∀ i, x i ≤ y i) :
    (List.ofFn x).prod ≤ (List.ofFn y).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    exact Nat.mul_le_mul (h 0) (ih _ _ fun i => h i.succ)

theorem leave_le (a : Layout s j) (f : Frame (K hm) j V)
    (h : Rank j.batch) (i : Fin 3) :
    f.leave a h i ≤ 2^s * V i := by
  by_cases e : i = j.batch.held
  · subst i
    have small := (read_length f.openAt j.batch.held).2
    simp only [PackedBranch.place,ite_true] at small
    have b : f.method.back f.widths ≤ f.method.extra f.widths :=
      mono _ _ (fun t => Nat.mul_le_mul_left _
        (ReaderSwap.round_loss f.method.pos f.method.second (f.widths t)).1)
    have e : j.exit ≤ 2^s * j.entry := by
      calc
        _ ≤ (j.p+2)^j.batch.s := Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)
        _ ≤ (2*(j.p+1))^j.batch.s := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (batch_bound a))
    rw [Method.cost_eq] at small
    simp only [Frame.leave,PackedBranch.place,ite_true,Method.give_eq]
    refine (Nat.mul_le_mul_left f.Q (Nat.mul_le_mul b e)).trans ?_
    exact (le_of_eq (by ac_rfl)).trans (Nat.mul_le_mul_left _ small)
  · simp only [Frame.leave,PackedBranch.place,e,↓reduceIte]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

def addresses (hm : 0 < m) (i : Fin 3) :
    {jobs : List Job} → {F G : Shapes s} → {q : Plan s jobs F G} → {V : Dots} →
    Flow (K hm) s W q V → List (List ℕ)
  | _,_,_,_,_,.done p => [sendList p i]
  | _,_,_,_,_,@Flow.fork _ _ _ _ j _ _ _ _ _ f g =>
    sendList f.openAt i :: (List.finRange j.batch.M).flatMap (fun h => addresses hm i (g h))
  | _,_,_,_,_,.sort _ _ => []

def calls (s : ℕ) (jobs : List Job) := (jobs.length+1)*2^(s*jobs.length)

def entries (s : ℕ) (jobs : List Job) (v : ℕ) := 2^(s*jobs.length)*v

structure FitsTable (r b : ℕ) (ws : List (List ℕ)) : Prop where
  count : ws.length ≤ r
  widths : ∀ w ∈ ws, w.length ≤ b
  values : ∀ w ∈ ws, ∀ a ∈ w, a < b

private theorem fan_count (a : Layout s j) (ws : Rank j.batch → List (List ℕ))
    (ok : ∀ i, (ws i).length ≤ calls s jobs) :
    ((List.finRange j.batch.M).flatMap ws).length + 1 ≤ calls s (j::jobs) := by
  have aux (l : List (Rank j.batch)) :
      (l.flatMap ws).length ≤ l.length*calls s jobs := by
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm (_*_)]
      exact Nat.add_le_add (ok b) ih
  have q : j.batch.M ≤ 2^s := (PackedHistory.bin_le ..).trans
    (Nat.pow_le_pow_right (by decide) (batch_bound a))
  have e := aux (List.finRange j.batch.M)
  rw [List.length_finRange] at e
  apply (Nat.add_le_add_right (e.trans (Nat.mul_le_mul_right _ q)) _).trans
  rw [calls,calls,List.length_cons,Nat.mul_succ s,pow_add,
    mul_comm (2^s),mul_assoc,Nat.succ_mul (jobs.length + 1)]
  exact Nat.add_le_add_left (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) _


private theorem row (p : Relabel V W) (i : Fin 3) (b : ℕ) (le : V i ≤ b) :
    (sendList p i).length ≤ b ∧ ∀ a ∈ sendList p i, a < b := by
  refine ⟨(read_length p i).1.le.trans ((read_length p i).2.trans le),?_⟩
  intro x hx
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
  exact (p.send i a).isLt.trans_le le

theorem addressed (f : Flow (K hm) s W q V) (i : Fin 3) :
    FitsTable (calls s jobs) (entries s jobs (V i)) (addresses hm i f) := by
  induction f with
  | @done V F G π perm eq p =>
    rw [addresses]
    have h := row p i _ (Nat.le_refl _)
    simp only [calls,entries,List.length_nil,Nat.mul_zero,pow_zero,one_mul,zero_add]
    exact ⟨le_rfl,fun _ m => (List.mem_singleton.mp m).symm ▸ h.1,
      fun _ m => (List.mem_singleton.mp m).symm ▸ h.2⟩
  | @fork j V l G a tail f g ih =>
    rw [addresses]
    have le : V i ≤ entries s (j::l) (V i) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have root := row f.openAt i _ le
    have upper (h : Rank j.batch) :
        entries s l (f.leave a h i) ≤ entries s (j::l) (V i) := by
      unfold entries
      rw [List.length_cons,Nat.mul_succ,pow_add,mul_assoc]
      exact Nat.mul_le_mul_left _ (leave_le a f h i)
    refine ⟨fan_count a _ (fun h => (ih h).count),?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|ht
      · exact root.1
      obtain ⟨h,_,m⟩ := List.mem_flatMap.mp ht
      exact ((ih h).widths _ m).trans (upper h)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|ht
      · exact root.2
      obtain ⟨h,_,m⟩ := List.mem_flatMap.mp ht
      exact fun b hb => ((ih h).values _ m b hb).trans_le (upper h)
  | sort =>
    rw [addresses]
    exact ⟨Nat.zero_le _,by simp,by simp⟩

theorem FitsTable.cells {r b : ℕ} {ws : List (List ℕ)} (f : FitsTable r b ws) :
    ws.flatten.length ≤ r*b := by
  apply le_trans _ (Nat.mul_le_mul_right _ f.count)
  have h := f.widths
  clear f
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm (_*_)]
    exact Nat.add_le_add (h w List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

end ThinMatmul.LiveCap.Inventory
