import RawCost
import RamWireBits

/-! Encode the computed register addresses directly as bit lists.
One leading bit distinguishes the end from a further coordinate.
Coordinates use the same self-delimiting unary field as the archive.
A comparison stops at the end of the shorter argument. -/
set_option autoImplicit false
namespace ThinMatmul.RawPort
open WordRAM.Flat.Physical WireNames Transpose
open Cascade.Compile (sum_bounded)

def pack : List ℕ → Bits
  | [] => [false]
  | n::l => true :: (num n ++ false :: pack l)

theorem parse_pack {l r : List ℕ} (h : pack l = pack r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [pack]
  | cons n l ih =>
    cases r with
    | nil => simp [pack] at h
    | cons m r =>
      simp only [pack,List.cons.injEq,true_and] at h
      have e := congrArg parse h
      rw [parse_num,parse_num,Prod.mk.injEq] at e
      exact congrArg₂ List.cons e.1 (ih e.2)

theorem pack_size {m : ℕ} (l : List ℕ) (h : ∀ i ∈ l, i < m) :
    (pack l).length ≤ l.length*(m+2)+1 := by
  induction l with
  | nil => simp [pack]
  | cons n l ih =>
    have hn := h n List.mem_cons_self
    have := ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))
    simp only [pack,List.length_cons,List.length_append,num_size,Nat.succ_mul]
    omega

variable {K I O R : Type} {G : Network K I O} {d z m : ℕ}
def bits (l : Labels z d R) (r : R) := pack (l.form.emit r [])

theorem bits_le (l : Labels z d R) (r : R) :
    (bits l r).length ≤ d*(z+2)+1 := by
  rw [bits,(l.form.emit_eq _ _).1,List.append_nil]
  have b := l.form.short r
  exact (pack_size _ (fun _ hi => (b.2 _ hi).trans_le l.small)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (b.1.trans l.short)) _)

theorem bits_probe (l : Labels z d R) (x y : R) :
    ((WordRAM.Flat.Physical.compare (bits l x) (bits l y)).1 = true ↔ x = y) ∧
    (WordRAM.Flat.Physical.compare (bits l x) (bits l y)).2 ≤ 4*(d*(z+2)+2) := by
  have h := compare_spec (bits l x) (bits l y)
  refine ⟨h.1.trans ⟨fun e => ?_,fun e => congrArg _ e⟩,
    h.2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (bits_le l y)))⟩
  have hit := parse_pack e
  rw [(l.form.emit_eq _ _).1,(l.form.emit_eq _ _).1,List.append_nil,List.append_nil] at hit
  exact l.form.inj hit

namespace RawCode
variable (g : RawCode G m) (s : Lists G m) (l : Labels z d G.Reg)

def tape := (g.records s).map (bits l)

theorem tape_exact : g.tape s l = (write G l).map pack := by
  rw [tape,← g.render_eq s l,render,List.map_map]
  rfl

def traffic := ((g.tape s l).map fun b => 4*(b.length+1)).sum

theorem traffic_le : g.traffic s l ≤
    (G.inputs.size + 2*G.gates.length + G.outputs.size)*(4*(d*(z+2)+2)) := by
  rw [traffic,tape,List.map_map,records_eq]
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ (queries_le G))
  exact fun i _ => Nat.mul_le_mul_left _ (Nat.succ_le_succ (bits_le l i))

end RawCode
end ThinMatmul.RawPort
