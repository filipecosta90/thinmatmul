import RamWireFreezeNames

/-! Assemble a canonical bit-name stream directly from the measured
first-occurrence pass. The sparse tag on an unused register has no
effect and the emitted program never traverses the register universe.
The comparison and source table access price q remains explicit. -/
namespace ThinMatmul.WordRAM.Flat.Freeze
open Straight
open Physical (Bits num)
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch)
open Transpose (Network)
variable {A B : Type} {I x y k r e a b c d u v : ℕ}

namespace Ingress

def field (i : ℕ) := true::num i

def tag (x : A × ℕ) := (x.1,field x.2)

def op : Move → Op
  | .clear i => .clear (field i)
  | .add i j => .add (field i) (field j)
  | .sub i j => .sub (field i) (field j)
  | .nop => .nop

def listing (l : Listing A B) : Raw A B :=
  ⟨l.inputs.map tag,l.body.map op,l.taps.map tag⟩

theorem occurs (P : Network Int A B) (i : P.Reg) (hi : i ∈ names P) :
    (Tag.sparse P).put i = field (index P i) := by
  let _ := P.eqReg
  change (if i ∈ names P then true::num (index P i) else false::(Tag.dense P).put i) = _
  rw [ite_eq_left hi]
  rfl

theorem listing_eq (P : Network Int A B) :
    listing (freeze P) = Raw.encode P (Tag.sparse P).put := by
  have gate (g : Transpose.Gate Int P.Reg) (hg : g ∈ P.gates) :
      op (instruction (index P) g) = Op.encode (Tag.sparse P).put g := by
    have h (i : P.Reg) (hi : i ∈ refs g) : (Tag.sparse P).put i = field (index P i) :=
      occurs P _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨g,hg,hi⟩)))
    cases g with
    | clear i => simp only [instruction,op,Op.encode,h i List.mem_cons_self]
    | add i j | sub i j =>
      simp only [instruction,op,Op.encode,h i List.mem_cons_self,
        h j (List.mem_cons_of_mem _ List.mem_cons_self)]
    | scale => rfl
  simp only [listing,freeze,List.map_map,Function.comp_def,Raw.encode,Raw.mk.injEq]
  refine ⟨?_,List.map_congr_left gate,?_⟩
  · apply List.map_congr_left
    intro i hi
    have m : P.input i ∈ names P := List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem hi))
    exact congrArg (fun j => (i,j)) (occurs P _ m).symm
  · apply List.map_congr_left
    intro i hi
    have m : P.output i ∈ names P := List.mem_append_right _ (List.mem_map_of_mem hi)
    exact congrArg (fun j => (i,j)) (occurs P _ m).symm

def leafOf (L : Frame I x y k r e u v) : Leaf I x y k r e u v :=
  ⟨L.keys,L.length,listing L.first,listing L.right,listing L.decode⟩

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

theorem leaf_eq (F : ListForm Int (Target I x y k) r e) (D : Batch F u v) :
    leafOf (frame F D) = leaf F D (.sparse _) (.sparse _) (.sparse _) := by
  simp only [leafOf,frame,leaf,listing_eq]

def write : {a b c d : ℕ} → Archive a b c d → Source a b c d
  | _,_,_,_,.start i j => .start i j
  | _,_,_,_,.step p L hi hx hk hu hv rows inner =>
    .step (write p) (leafOf L) hi hx hk hu hv rows inner

theorem write_eq (s : Script a b c d) : write (extract s) = source s := by
  induction s with
  | vector => rfl
  | stage p F D _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [extract,write,ih,leaf_eq,source]

/-- Each bit and each record costs a constant to write. The size
counter is only used for accounting. Typed port labels and keys
pass through unchanged and are charged by the physical compiler. -/
def pack (s : Script a b c d) (q : ℕ) :=
  let r := read q s
  let t := write r.1
  (t,r.2+16*t.size)

theorem pack_eq (s : Script a b c d) (q : ℕ) :
    (pack s q).1 = source s ∧ (pack s q).2 = fee s q + 16*(source s).size := by
  simp only [pack,fee,read_eq,write_eq,and_self]

theorem assemble (s : Script a b c d) (q : ℕ) :
    let y := pack s q
    let z := y.1
    let n := (extract s).size
    let M := (2*(2*n+1)+3)*n
    z.archive = extract s ∧ z.size ≤ M ∧
    Tape.read (replay z.archive).tape = some (machine s.emit.P) ∧
    y.2 + z.cost + z.archive.physicalSetup ≤
      d*(4096*(q+1)*(n+1)^2) + 16*M + d*(512*(M+1)^2) + d*(2^46*(n+1)^3) ∧
    z.archive.physicalProbe ≤ 2^30*(n+1)^2 := by
  obtain ⟨tape,numbering,physical,probe⟩ := stream_run s
  have m := source_size s le_rfl
  dsimp only
  rw [(pack_eq s q).1,(pack_eq s q).2]
  exact ⟨source_ok s,m,tape,Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (fee_bound s q) (Nat.mul_le_mul_left _ m)) numbering) physical,probe⟩

end Ingress
end ThinMatmul.WordRAM.Flat.Freeze
