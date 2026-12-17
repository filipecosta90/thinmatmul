import RamWireFreezeScript

/-! First-order register occurrence tables with no source equality
oracle. Each name is a bit string. The search on any one requested
name probes at most a constant times the total length of the
candidate records, even if their lengths differ greatly. -/
namespace ThinMatmul.WordRAM.Flat.Freeze
open Physical Transpose
variable {A B R : Type} {n m : ℕ}

def Bill.Paid (b : Bill) (n : ℕ) : Prop := b.calls ≤ n ∧ b.work ≤ 20*n ∧ b.digits ≤ n

theorem unpaid : Bill.nil.Paid 0 := ⟨le_rfl,Nat.zero_le _,le_rfl⟩

theorem Bill.join {b c : Bill} (x : b.Paid n) (y : c.Paid m) :
    (b.plus c).Paid (n+m) :=
  ⟨Nat.add_le_add x.1 y.1,(Nat.add_le_add x.2.1 y.2.1).trans_eq (mul_add ..).symm,
    Nat.add_le_add x.2.2 y.2.2⟩

def load (l : List Bits) := (l.map List.length).sum + l.length

theorem search_paid (x : Bits) (l : List Bits) :
    (search Test.bits x l).2.Paid (load l) := by
  induction l with
  | nil => exact unpaid
  | cons i l ih =>
    have a : (Test.bits.compare x i).2 ≤ 20*(i.length+1) :=
      Test.bits_fit (l:=[i]) (n:=i.length) (by simp) _ _ List.mem_cons_self
    rw [show load (i::l) = i.length+1+load l by simp [load];omega]
    rw [search]
    split
    · exact ⟨by dsimp;omega, a.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)),
        Nat.zero_le _⟩
    exact Bill.join ⟨Nat.succ_pos _,a,Nat.succ_pos _⟩ ih

theorem paid_scan (f : A → B × Bill) (l : List A) (arity : A → ℕ)
    (h : ∀ x, (f x).2.Paid (arity x*n)) :
    (scan f l).2.Paid ((l.map arity).sum*n) := by
  induction l with
  | nil => simpa [scan] using unpaid
  | cons i l ih =>
    rw [scan,List.map_cons,List.sum_cons,add_mul]
    exact Bill.join (h _) ih

inductive Op where
  | clear (x : Bits)
  | add (x y : Bits)
  | sub (x y : Bits)
  | nop

def Op.gate : Op → Gate Int Bits
  | .clear x => .clear x
  | .add x y => .add x y
  | .sub x y => .sub x y
  | .nop => .scale 0 []

def Op.refs (g : Op) := Flat.refs g.gate

def Op.encode (u : R → Bits) : Gate Int R → Op
  | .clear x => .clear (u x)
  | .add x y => .add (u x) (u y)
  | .sub x y => .sub (u x) (u y)
  | .scale _ _ => .nop

theorem Op.encoded_refs (u : R → Bits) (g : Gate Int R) :
    (encode u g).refs = (Flat.refs g).map u := by cases g <;> rfl

theorem Op.cost (l : List Bits) (g : Op) :
    (number Test.bits l g.gate).2.Paid (g.refs.length * load l) := by
  have h (x : Bits) := search_paid x l
  cases g with
  | nop => simpa only [gate,refs,Flat.refs,number,List.length_nil,zero_mul] using unpaid
  | clear x => simpa [gate,number,refs,Flat.refs] using h x
  | add x y | sub x y =>
    simpa [gate,number,refs,Flat.refs,two_mul] using Bill.join (h x) (h y)

structure Raw (A B : Type) where
  inputs : List (A × Bits)
  gates : List Op
  outputs : List (B × Bits)

namespace Raw

def encode (P : Network Int A B) (f : P.Reg → Bits) : Raw A B :=
  ⟨P.inputs.entries.map (fun a => (a,f (P.input a))),
    P.gates.map (Op.encode f),P.outputs.entries.map (fun b => (b,f (P.output b)))⟩

variable (r : Raw A B)
def labels : List Bits :=
  r.inputs.map Prod.snd ++ r.gates.flatMap Op.refs ++ r.outputs.map Prod.snd

def records := r.inputs.length + r.gates.length + r.outputs.length

def size := r.records + load r.labels

def field (l : List Bits) (a : A × Bits) : (A × ℕ) × Bill :=
  let p := search Test.bits a.2 l
  ((a.1,p.1.length),p.2)

def read : Listing A B × Bill :=
  let l := r.labels
  let x := scan (field l) r.inputs
  let y := scan (fun g : Op => number Test.bits l g.gate) r.gates
  let z := scan (field l) r.outputs
  (⟨x.1,y.1,z.1⟩,(x.2.plus y.2).plus z.2)

def cost :=
  let b := r.read.2
  b.work + 8*b.digits + 8*(b.calls + 8*r.size + 1)

theorem field_paid (l : List Bits) (xs : List (A × Bits)) :
    (scan (field l) xs).2.Paid (xs.length*load l) := by
  have h := paid_scan (field l) xs (fun _ => 1) (n:=load l) (fun x => by
    rw [one_mul];exact search_paid _ _)
  simpa only [List.map_const',List.sum_replicate_nat,mul_one] using h

theorem read_paid : r.read.2.Paid (r.labels.length * load r.labels) := by
  have h := paid_scan (fun g : Op => number Test.bits r.labels g.gate) r.gates
    (fun g => g.refs.length) (Op.cost r.labels)
  have a := Bill.join (Bill.join (field_paid r.labels r.inputs) h) (field_paid r.labels r.outputs)
  rw [←List.length_flatMap,←add_mul,←add_mul] at a
  have b : r.inputs.length + (r.gates.flatMap Op.refs).length + r.outputs.length =
      r.labels.length := by simp only [labels,List.length_append,List.length_map]
  rw [b] at a
  exact a

theorem bound (le : r.size ≤ n) :
    r.read.2.calls ≤ n^2 ∧ r.read.2.digits ≤ n^2 ∧ r.cost ≤ 128*(n+1)^2 := by
  have b : load r.labels ≤ n := (Nat.le_add_left ..).trans le
  have a : r.labels.length ≤ n := (Nat.le_add_left ..).trans b
  have c : r.labels.length*load r.labels ≤ n^2 := (Nat.mul_le_mul a b).trans_eq (sq _).symm
  obtain ⟨x,y,z⟩ := r.read_paid
  refine ⟨x.trans c,z.trans c,?_⟩
  unfold cost
  dsimp only
  rw [add_sq]
  omega

theorem sized : r.read.1.size = r.records := by
  simp only [read,Listing.size,scan_map,List.length_map,records]

theorem encoded (P : Network Int A B) (f : P.Reg → Bits) :
    (encode P f).labels = (names P).map f := by
  have g : (P.gates.map (Op.encode f)).flatMap Op.refs = (P.gates.flatMap refs).map f := by
    induction P.gates with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.flatMap_cons,Op.encoded_refs,ih,List.map_append]
  simp only [labels,encode,names,g,List.map_append,List.map_map,Function.comp_def]

theorem exact (P : Network Int A B) (f : P.Reg → Bits) (inj : Function.Injective f) :
    (encode P f).read.1 = freeze P := by
  let _ := P.eqReg
  have e (x : P.Reg) : (search Test.bits (f x) ((names P).map f)).1.length = index P x := by
    have h (l : List P.Reg) : search Test.bits (f x) (l.map f) = search (rendered f inj) x l := by
      induction l with
      | nil => rfl
      | cons i l ih => simp only [List.map_cons,search,ih];rfl
    rw [h,ordinal,num_size]
    rfl
  have g : (fun i => (number Test.bits ((names P).map f) (Op.encode f i).gate).1) =
      instruction (index P) := by
    funext i
    cases i <;> simp only [Op.encode,Op.gate,number,instruction,e]
  rw [read,encoded]
  simp only [scan_map,encode,List.map_map,Function.comp_def,field,e,g,freeze]

end Raw
end ThinMatmul.WordRAM.Flat.Freeze
