import ThinMatmul.PopulationSlots
import ThinMatmul.PopulationRegular
import ThinMatmul.MultiChoose

/-!
The coordinate counts factor over the chosen positions and the rest.
A parent bounds the slots of every child in all three orientations.
Positivity of the child forces its parent to have at least one full
copy group and one full dot group.
-/
namespace ThinMatmul.MultiState
open ThinMatmul.Population ThinMatmul.Interpolate ThinMatmul.BatchCanonical
variable {s l t I U V W A a b c r p d m v n k L : Nat}
  {w : Labels l} {G : Config s}

def Config.Within (G : Config s) (A : Nat) :=
  G.copies*G.xy*G.zx*(List.ofFn (Shape.x ∘ G.factors)).prod ≤ A ∧
  G.copies*G.yz*G.xy*(List.ofFn (Shape.y ∘ G.factors)).prod ≤ A ∧
  G.copies*G.zx*G.yz*(List.ofFn (Shape.z ∘ G.factors)).prod ≤ A

def Config.Live (G : Config s) :=
  0 < G.copies ∧ 0 < G.xy ∧ 0 < G.yz ∧ 0 < G.zx ∧
    ∀ i, 0 < (G.factors i).x ∧ 0 < (G.factors i).y ∧ 0 < (G.factors i).z

theorem Config.within_turn : G.turn.Within A ↔ G.Within A :=
  ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem Config.within_reflect : G.reflect.Within A ↔ G.Within A := by
  simp only [Within,reflect,Nat.mul_right_comm G.copies G.zx G.xy,
    Nat.mul_right_comm G.copies G.yz G.zx,Nat.mul_right_comm G.copies G.xy G.yz]
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

theorem Config.live_turn : G.turn.Live ↔ G.Live := by
  simp only [Live,turn,Function.comp_apply,Shape.turn]
  grind

theorem Config.live_reflect : G.reflect.Live ↔ G.Live := by
  simp only [Live,reflect,Function.comp_apply,Shape.reflect]
  grind

theorem prod_const (l m : Nat) : (List.ofFn (fun _ : Fin l => m)).prod = m^l := by
  rw [← list_of_range,List.map_const',List.length_finRange,List.prod_replicate_nat]

namespace Split
variable (π : Split s l t) (rest : Fin t → Shape)

theorem join_perm {D : Type} (x : Fin l → D) (y : Fin t → D) :
    (List.ofFn (π.join x y)).Perm (List.ofFn x ++ List.ofFn y) := by
  let e := fun i : Fin l => π.pos (.inl i)
  let f := fun i : Fin t => π.pos (.inr i)
  have inj : Function.Injective π.pos :=
    fun i j h => by simpa [π.at_pos] using congrArg π.read h
  have nd : ((List.finRange l).map e ++ (List.finRange t).map f).Nodup := by
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · exact List.Pairwise.map _ (fun _ _ h eq => h (Sum.inl.inj (inj eq))) (List.nodup_finRange _)
    · exact List.Pairwise.map _ (fun _ _ h eq => h (Sum.inr.inj (inj eq))) (List.nodup_finRange _)
    · intro i hi j hj eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
      have : Sum.inl u = (Sum.inr v : Fin l ⊕ Fin t) := inj eq
      contradiction
  have h : (List.finRange s).Perm ((List.finRange l).map e ++ (List.finRange t).map f) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr
    intro i
    rw [List.mem_append,List.mem_map,List.mem_map]
    have hi := π.at_read i
    constructor
    · intro _
      cases h : π.read i with
      | inl u => rw [h] at hi; exact .inl ⟨u,List.mem_finRange _,hi⟩
      | inr v => rw [h] at hi; exact .inr ⟨v,List.mem_finRange _,hi⟩
    · exact fun _ => List.mem_finRange _
  have q := h.map (π.join x y)
  rw [List.map_append,List.map_map,List.map_map,list_of_range,list_of_range,list_of_range] at q
  change (List.ofFn _).Perm (List.ofFn (π.first (π.join x y)) ++
    List.ofFn (π.last (π.join x y))) at q
  rw [first_join,last_join] at q
  exact q

theorem factor_prod (x : Fin l → Shape) (f : Shape → Nat) :
    (List.ofFn (f ∘ π.join x rest)).prod =
      (List.ofFn (f ∘ x)).prod * (List.ofFn (f ∘ rest)).prod := by
  have h := perm_prod ((π.join_perm x rest).map f)
  rwa [List.map_append,List.prod_append,List.map_ofFn,List.map_ofFn,List.map_ofFn] at h

theorem within (z : Block l) :
    (π.config I U V W z rest).Within A ↔
      I*(List.ofFn z.x).prod * (U*(W*(List.ofFn (Shape.x ∘ rest)).prod)) ≤ A ∧
      I*V*(List.ofFn z.y).prod * (U*(List.ofFn (Shape.y ∘ rest)).prod) ≤ A ∧
      I*V*(List.ofFn z.z).prod * (W*(List.ofFn (Shape.z ∘ rest)).prod) ≤ A := by
  simp only [Config.Within,config,π.factor_prod]
  rw [show Shape.x ∘ z.active = z.x from rfl,show Shape.y ∘ z.active = z.y from rfl,
    show Shape.z ∘ z.active = z.z from rfl]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem within_parent :
    (π.config I U V W (parent l a b r) rest).Within A ↔
      I*(a+1)^l * (U*(W*(List.ofFn (Shape.x ∘ rest)).prod)) ≤ A ∧
      I*V*(b+r)^l * (U*(List.ofFn (Shape.y ∘ rest)).prod) ≤ A ∧
      I*V*(b+r+a)^l * (W*(List.ofFn (Shape.z ∘ rest)).prod) ≤ A := by
  rw [π.within]
  simp only [parent,prod_const]

theorem bound_child (size : (p+1)*r = b+c+a)
    (reg : RegularBatch L n k l p a b c r d m v w)
    (h : (π.config I U V W (parent l a b r) rest).Within A) :
    (π.config (nextCopies I d m v) U (nextDot V p d v w) W (child a b c w) rest).Within A := by
  obtain ⟨x,y,z⟩ := (π.within_parent rest).mp h
  rw [π.within]
  simp only [child,prod_const]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (copies_monotone _ _ _ reg.npos))) x,
    Nat.le_trans (Nat.mul_le_mul_right _ (slots_source size reg.mpos reg.room)) y,
    Nat.le_trans (Nat.mul_le_mul_right _ (slots_target size reg.mpos reg.room)) z⟩

theorem live (z : Block l) :
    (π.config I U V W z rest).Live ↔
      0 < I ∧ 0 < U ∧ 0 < V ∧ 0 < W ∧
      (∀ i, 0 < z.x i ∧ 0 < z.y i ∧ 0 < z.z i) ∧
      (∀ i, 0 < (rest i).x ∧ 0 < (rest i).y ∧ 0 < (rest i).z) := by
  simp only [Config.Live,config]
  rw [π.all]
  simp [join,π.at_pos,Block.active]

theorem positive_parent (reg : RegularBatch L n k l p a b c r d m v w)
    (h : (π.config (nextCopies I d m v) U (nextDot V p d v w) W (child a b c w) rest).Live) :
    (π.config I U V W (parent l a b r) rest).Live ∧
      0 < copyCount I d m v ∧ 0 < dotCount V p l := by
  obtain ⟨ci,u,cv,z,_,pos⟩ := (π.live rest _).mp h
  have groups : 0 < copyCount I d m v := Nat.pos_of_mul_pos_left ci
  have dots : 0 < dotCount V p l := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right cv)
  have i : 0 < I := Nat.lt_of_lt_of_le (Nat.div_pos_iff.mp groups).1 (Nat.div_pos_iff.mp groups).2
  have j : 0 < V := Nat.lt_of_lt_of_le (Nat.div_pos_iff.mp dots).1 (Nat.div_pos_iff.mp dots).2
  refine ⟨(π.live rest _).mpr ⟨i,u,j,z,?_,pos⟩,groups,dots⟩
  intro x
  have := reg.bpos
  simp only [parent]
  omega

end Split
end ThinMatmul.MultiState
