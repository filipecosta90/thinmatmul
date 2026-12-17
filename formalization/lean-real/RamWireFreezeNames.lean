import RamWireFreezeSource

/-! A materialized occurrence stream is a sufficient input description
for replay. Its construction from higher-level functions remains a
separate charge. The dense and occurrence tags below witness that a
concrete input always exists, with the latter avoiding any size charge
for unused registers. -/
namespace ThinMatmul.WordRAM.Flat.Freeze
open Straight
open Physical (Bits num)
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch Keys)
open Transpose (Network)
variable {A B : Type} {z I x y k r e a b c d u v : ℕ}

structure Tag (P : Network Int A B) where
  put : P.Reg → Bits
  unique : Function.Injective put

namespace Tag
variable (P : Network Int A B)

def dense : Tag P where
  put := by letI := P.eqReg;exact fun i => num (P.regs.entries.idxOf i)
  unique := by
    let _ := P.eqReg
    intro x y e
    have a := List.idxOf_lt_length_of_mem (P.regs.covers x)
    have b := List.idxOf_lt_length_of_mem (P.regs.covers y)
    have h : P.regs.entries.idxOf x = P.regs.entries.idxOf y := Physical.same_num.mp e
    exact (List.getElem_idxOf a).symm.trans
      ((show P.regs.entries[P.regs.entries.idxOf x] = P.regs.entries[P.regs.entries.idxOf y]
        by simp [h]).trans (List.getElem_idxOf b))

def sparse : Tag P where
  put := by
    letI := P.eqReg
    exact fun i => if i ∈ names P then true::num (index P i) else false::(dense P).put i
  unique := by
    let _ := P.eqReg
    intro x y e
    by_cases hx : x ∈ names P <;> by_cases hy : y ∈ names P <;>
      simp only [hx,hy,ite_false,ite_true,List.cons.injEq,Bool.false_eq_true,
        Bool.true_eq_false,false_and,true_and] at e
    · have a := List.idxOf_lt_length_of_mem hx
      have b := List.idxOf_lt_length_of_mem hy
      have h : (names P).idxOf x = (names P).idxOf y := Physical.same_num.mp e
      exact (List.getElem_idxOf a).symm.trans
        ((show (names P)[(names P).idxOf x] = (names P)[(names P).idxOf y]
          by simp [h]).trans (List.getElem_idxOf b))
    · exact (dense P).unique e

def short (t : Tag P) (n : ℕ) := ∀ i ∈ names P, (t.put i).length ≤ n

theorem sparse_short : short P (sparse P) (2*(freeze P).size+1) := by
  let _ := P.eqReg
  intro i hi
  change (if i ∈ names P then true::num (index P i) else false::(dense P).put i).length ≤ _
  rw [ite_eq_left hi,List.length_cons,Physical.num_size]
  exact code P i

theorem encoded_size (t : Tag P) (h : short P t z) :
    (Raw.encode P t.put).size ≤ (2*z+3)*(freeze P).size := by
  let q := Raw.encode P t.put
  have w (l : List P.Reg) (sub : ∀ i ∈ l, i ∈ names P) :
      ((l.map t.put).map List.length).sum ≤ z*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,add_comm _ z]
      exact Nat.add_le_add (h i (sub _ List.mem_cons_self))
        (ih (fun x hx => sub _ (List.mem_cons_of_mem _ hx)))
  have a : q.records = (freeze P).size := by
    rw [←q.sized,Raw.exact P t.put t.unique]
  change q.size ≤ _
  rw [Raw.size,a,load,Raw.encoded P,List.length_map]
  have b := short_names P
  have c := (w (names P) (by simp)).trans (Nat.mul_le_mul_left _ b)
  apply (Nat.add_le_add le_rfl (Nat.add_le_add c b)).trans
  exact le_of_eq (by ring)

end Tag

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

def leaf (F : ListForm Int (Target I x y k) r e) (D : Batch F u v)
    (p : Tag D.first) (q : Tag D.right) (s : Tag D.decode) : Leaf I x y k r e u v :=
  ⟨List.ofFn F.choose,List.length_ofFn,
    Raw.encode D.first p.put,Raw.encode D.right q.put,Raw.encode D.decode s.put⟩

theorem leaf_ok (F : ListForm Int (Target I x y k) r e) (D : Batch F u v)
    (p : Tag D.first) (q : Tag D.right) (s : Tag D.decode) :
    (leaf F D p q s).frame = frame F D := by
  simp only [leaf,Leaf.frame,frame,Raw.exact D.first _ p.unique,Raw.exact D.right _ q.unique,
    Raw.exact D.decode _ s.unique]

theorem leaf_limit (F : ListForm Int (Target I x y k) r e) (D : Batch F u v)
    (p : Tag D.first) (q : Tag D.right) (s : Tag D.decode)
    (hp : Tag.short D.first p z) (hq : Tag.short D.right q z)
    (hs : Tag.short D.decode s z) :
    (leaf F D p q s).size ≤ (2*z+3)*(frame F D).size := by
  unfold leaf Leaf.size frame Frame.size
  dsimp only
  rw [mul_add,mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Tag.encoded_size _ _ hp))
    (Tag.encoded_size _ _ hq)) (Tag.encoded_size _ _ hs)

def source : {a b c d : ℕ} → Script a b c d → Source a b c d
  | _,_,_,_,.vector i j => .start i j
  | _,_,_,_,.stage p F D _ _ _ _ hi hx hk hu hv rows inner _ _ _ =>
    .step (source p) (leaf F D (.sparse _) (.sparse _) (.sparse _)) hi hx hk hu hv rows inner

theorem source_ok (s : Script a b c d) : (source s).archive = extract s := by
  induction s with
  | vector => rfl
  | stage p F D _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [source,Source.archive,leaf_ok,ih,extract]

theorem source_size (s : Script a b c d) (le : (extract s).size ≤ z) :
    (source s).size ≤ (2*(2*z+1)+3)*(extract s).size := by
  have raw {X Y : Type} (P : Network Int X Y) (h : (freeze P).size ≤ z) :
      Tag.short P (.sparse _) (2*z+1) := fun i m => (Tag.sparse_short P i m).trans (by omega)
  induction s with
  | vector => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  | stage p F D _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [extract,Archive.size] at le
    have f : (frame F D).size ≤ z := by omega
    simp only [frame,Frame.size] at f
    have b := leaf_limit F D _ _ _ (raw D.first (by omega)) (raw D.right (by omega))
      (raw D.decode (by omega))
    rw [source,Source.size,extract,Archive.size,mul_add,mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) b)
      (ih (by omega))

theorem stream_run (s : Script a b c d) :
    let t := source s
    let n := (extract s).size
    let M := (2*(2*n+1)+3)*n
    Tape.read (replay t.archive).tape = some (machine s.emit.P) ∧
      t.cost ≤ d*(512*(M+1)^2) ∧
      t.archive.physicalSetup ≤ d*(2^46*(n+1)^3) ∧
      t.archive.physicalProbe ≤ 2^30*(n+1)^2 := by
  dsimp only
  rw [source_ok]
  exact ⟨archived s,((source s).bounded (source_size s le_rfl)).2,Archive.physical_bound s⟩

end ThinMatmul.WordRAM.Flat.Freeze
