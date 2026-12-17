import VectorBranchDense

/-!
# Simultaneous reader columns of a binary split

Each word of column indices determines its entire binary labelling.
Consequently all rank branches fit into a single tensor power. Each
factor of this power takes one sparse layer on the parent coordinates.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open BatchRestriction (Cell cells axes_mem)
open PackedHistory (Batch Rank Active)
open PackedBranch (Reader readers)
open Interpolate (Local prod sourceLength targetLength dots_canonical)
open Panel (indices indices_cover)
noncomputable section
variable {m P B p a b c r n u v d : ℕ} {hm : 0 < m}
    {w : Batch} {R X Y : Type} [DecidableEq R]

def Small (hm : 0 < m) (P B d : ℕ) {X Y : Type} (F : Y → X → K hm) :=
  ∃ c : Circuit hm P B X Y F, c.fs.length ≤ d

def full {xs : List X} (all : ∀ i, i ∈ xs) : X ≃ On xs :=
  ⟨fun x => ⟨x,all x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

namespace Fork

abbrev Digit (p u v : ℕ) := (Fin (p+2) × Fin u) ⊕ Fin v

def label : Digit p u v → Fin 4
  | .inl _ => 0
  | .inr _ => 3

def address : Digit p u v → Local (p+2)
  | .inl t => (t.1,t.2.val)
  | .inr i => (0,i.val)

def widths (u v : ℕ) (l : Fin 4) := if l = 3 then v else u

abbrev Child (p u v : ℕ) (A : Active R w) :=
  Σ h : Rank w, On (readers p (A.labels h) (widths u v))

def code {A : Active R w} (y : Child p u v A) (i : Fin w.s) : Digit p u v :=
  have ht : y.2.val.2 i < widths u v (A.labels y.1 i) :=
    (axes_mem ..).mp (MultiTensor.member y.2.property).2 i
  if e : A.labels y.1 i = 3 then .inr ⟨y.2.val.2 i,by simpa [widths,e] using ht⟩
  else .inl (y.2.val.1 i,⟨y.2.val.2 i,by simpa [widths,e] using ht⟩)

theorem label_code {A : Active R w} (y : Child p u v A) (i : Fin w.s) :
    label (code y i) = A.labels y.1 i := by
  rcases A.labels_binary y.1 i with h|h <;> simp [code,h,label]

theorem address_code {A : Active R w} (y : Child p u v A) (i : Fin w.s) :
    address (code y i) = (y.2.val.1 i,y.2.val.2 i) := by
  by_cases h : A.labels y.1 i = 3
  · have z : y.2.val.1 i = 0 := Fin.ext (dots_canonical _ _ _
      (MultiTensor.member y.2.property).1 i (by simp [h]))
    simp [code,h,address,z]
  · simp [code,h,address]

theorem code_inj {A : Active R w} : Function.Injective (code (p:=p) (u:=u) (v:=v) (A:=A)) := by
  rintro ⟨g,x⟩ ⟨h,y⟩ he
  have e : g = h := A.labels_order (fun i =>
    ((label_code ⟨h,y⟩ i).symm.trans
      ((congrArg label (congrFun he.symm i)).trans (label_code ⟨g,x⟩ i))).le)
  subst h
  have t (i) : (x.val.1 i,x.val.2 i) = (y.val.1 i,y.val.2 i) :=
    (address_code ⟨g,x⟩ i).symm.trans
      ((congrArg address (congrFun he i)).trans (address_code ⟨g,y⟩ i))
  have e : x = y := Subtype.ext (Prod.ext (funext fun i => congrArg Prod.fst (t i))
    (funext fun i => congrArg Prod.snd (t i)))
  rw [e]

theorem simultaneous (A : Active R w) (count : (p+2)*u+v = (p+1)*n)
    (small : (p+1)*n ≤ P)
    (M : Fin 4 → Local (p+2) → Cell p n → K hm)
    (height : ∀ l y i, Bound (2^B) (M l y i)) :
    Small hm P B w.s (fun (y : Child p u v A) (x : On (indices (cells p n) w.s)) =>
      prod (fun i => M (A.labels y.1 i) (y.2.val.1 i,y.2.val.2 i) (x.val i))) := by
  let j : Digit p u v ≃ Cell p n := Fintype.equivOfCardEq (by simp [Digit,Cell,count])
  let ys := (Finset.univ : Finset (Digit p u v)).toList
  have room : ys.length ≤ P := by simpa [ys,Digit,count] using small
  let C := Circuit.dense j j.injective ys (Finset.nodup_toList _) (by simp [ys]) room
    (F:=fun t x => M (label t) (address t) x) (fun _ _ => height ..)
  let D := (C.power w.s).input code code_inj
    (F':=fun (y : Child p u v A) x =>
      prod (fun i => M (A.labels y.1 i) (y.2.val.1 i,y.2.val.2 i) (x i)))
    (by intro y x; simp only [label_code,address_code])
  refine ⟨D.output (full (indices_cover _)) (fun _ _ => rfl),?_⟩
  simp only [Circuit.output,List.length_map]
  change (C.power w.s).fs.length ≤ w.s
  rw [Circuit.power_length]
  exact (Nat.mul_one _).le

theorem input (A : Active R w) (size : (p+1)*r = b+c+a) (small : (p+1)*(b+r+a) ≤ P)
    (height : 2*(p+1) ≤ 2^B) :
    Small hm P B w.s (fun (y : Σ h, On (readers p (A.labels h) (sourceLength a b c)))
      (x : On (indices (cells p (b+r)) w.s)) =>
        PackedBranch.input (BinarySplit.laws (K hm) size) A y.1 y.2.val x.val) := by
  have cnt : (p+2)*b+(c+a) = (p+1)*(b+r) := by
    rw [Nat.mul_add (p+1),size]; ring
  exact simultaneous A cnt (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ a)) small)
    (BinarySplit.inputMap a b c r) (fun _ _ _ => (Bound.input ..).weaken (by omega))

theorem output (A : Active R w) (size : (p+1)*r = b+c+a) (small : (p+1)*(b+r+a) ≤ P)
    (height : 2*(p+1) ≤ 2^B) :
    Small hm P B w.s (fun (y : Σ h, On (readers p (A.labels h) (targetLength a b c)))
      (x : On (indices (cells p (b+r+a)) w.s)) =>
        PackedBranch.output (BinarySplit.laws (K hm) size) A y.1 y.2.val x.val) := by
  have cnt : (p+2)*(b+a)+c = (p+1)*(b+r+a) := by
    rw [Nat.mul_add (p+1),Nat.mul_add (p+1),size]; ring
  exact simultaneous A cnt small (BinarySplit.outputMap a b c r)
    (fun _ _ _ => (Bound.output ..).weaken height)

end Fork
end
end ThinMatmul.IntegralAlgebra.VectorBranch
