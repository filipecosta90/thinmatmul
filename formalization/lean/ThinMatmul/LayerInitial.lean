import ThinMatmul.LayerPacking
import ThinMatmul.MultiInitial

/-!
# The last first-input pass

All initial factors have output X and common length p. Their first
forms use one tensor power of transposed interpolation. Neither the
source address nor the output slot contains the yz coordinate.
-/

namespace ThinMatmul.Layer.Initial
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
open ThinMatmul.MultiState ThinMatmul.BatchRestriction
universe u
variable {K : Type u} [Field K] {s p : Nat}

def view (x : Word s (Fin p)) : Fin s → Nat := fun i => (x i).val

theorem word_perm (s p : Nat) :
    ((indices (Schedule.fin p) s).map view).Perm (axes s (fun _ => p)) := by
  apply onto
  · rw [List.Nodup,List.pairwise_map]
    exact (indices_nodup _ (List.nodup_finRange p) s).imp fun ne h =>
      ne (funext fun i => Fin.ext (congrFun h i))
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact (axes_mem _ _).mpr fun i => (y i).isLt
  · rw [List.length_map,indices_size,Schedule.size_fin,axes_length]
    induction s with
    | zero => simp
    | succ s ih => rw [List.ofFn_succ,List.prod_cons,Nat.pow_succ',ih]

theorem test {a b c : Nat} (i g : Fin a) (j h : Fin b) (k u : Fin c) (x y : K) :
    (if i = g ∧ j = h ∧ k = u then x else 0)*y =
      if g = i then if h = j then if u = k then x*y else 0 else 0 else 0 := by
  grind

variable (G : Config s) (q : Fin p → K)

theorem reduce (u : G.Wire) (v : G.X → K) :
    total (G.tensor K).xs (fun x => (G.weights (fun _ => q)).left x u * v x) =
      total (axes s (Shape.x ∘ G.factors)) fun j =>
        G.linear (fun _ => q) .x j u.2 * v (u.1.1,u.1.2.1,u.1.2.2.2,j) := by
  change total (schedule G.copies G.xy G.zx (Shape.x ∘ G.factors))
    (fun x => G.left (fun _ => q) x u * v x) = _
  simp only [schedule,total_cross,Config.left,test,outside]
  rw [BatchRestriction.select _ (List.nodup_finRange _) _ (List.mem_finRange _),
    BatchRestriction.select _ (List.nodup_finRange _) _ (List.mem_finRange _),
    BatchRestriction.select _ (List.nodup_finRange _) _ (List.mem_finRange _)]

variable (distinct : Function.Injective q)
  (live : 0 < G.copies ∧ 0 < G.xy ∧ 0 < G.zx) (hp : 0 < p)

def pass : Pass K G.X G.Wire where
  T := Fin G.copies × Fin G.xy × Fin G.zx
  enumeration := (Schedule.fin _).pair ((Schedule.fin _).pair (Schedule.fin _))
  base := (⟨0,live.1⟩,⟨0,live.2.1⟩,⟨0,live.2.2⟩)
  p := p
  d := s
  m := p
  M := Power.interpolation q distinct
  place _ := id
  inj _ := fun _ _ e => e
  keep _ _ := true
  source a x := (a.1,a.2.1,a.2.2,view x)
  pick u := ((u.1.1,u.1.2.1,u.1.2.2.2), fun i => ⟨u.2 i % p,Nat.mod_lt _ hp⟩)

theorem same_slot (a : Fin G.copies) (i : Fin G.xy) (j j' : Fin G.yz) (k : Fin G.zx)
    (x : Fin s → Nat) :
    (pass G q distinct live hp).pick ((a,i,j,k),x) =
      (pass G q distinct live hp).pick ((a,i,j',k),x) := rfl

theorem run (allX : ∀ i, (G.factors i).output = .x ∧ (G.factors i).x = p)
    (u : G.Wire) (hu : u ∈ G.wires (fun _ => p)) (v : G.X → K) :
    (pass G q distinct live hp).eval v u =
      total (G.tensor K).xs (fun x => (G.weights (fun _ => q)).left x u * v x) := by
  have h (i : Fin s) : u.2 i < p :=
    (axes_mem ..).mp (MultiTensor.member hu).2 i
  have eq : Shape.x ∘ G.factors = fun _ => p := funext fun i => (allX i).2
  rw [reduce,eq,← total_perm _ (word_perm s p),total_map]
  apply total_congr
  intro x _
  apply congrArg (· * v (u.1.1,u.1.2.1,u.1.2.2.2,view x))
  apply congrArg prod
  funext i
  simp [pass,Power.interpolation,Power.transpose,Vandermonde.D,Shape.weight,h i,
    (allX i).1,view,Nat.mod_eq_of_lt (h i)]
  rfl

theorem size : (pass G q distinct live hp).enumeration.size =
    G.copies * (G.xy * G.zx) := by
  simp [pass]

theorem fits {t N P W C : Nat} (fan : p ≤ P) (d : 0 < s) (width : s ≤ W)
    (reserve : ((C+1)*(s*2))^s ≤ t) (pos : 0 < C)
    (space : (C+1)*(t*(G.copies*(G.xy*G.zx))*p^s) ≤ C*N) :
    (pass G q distinct live hp).Fits t N P W :=
  Pass.fits_of_space _ fan d width reserve pos (by rw [size]; exact space)

end ThinMatmul.Layer.Initial
