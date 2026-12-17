import ThinMatmul.IntegralLayers

/-!
# Edge support and grade laws under clearing

Support means the list of allowed predecessors, so even an edge
of weight zero is retained. This avoids any assumption on zero
divisors in the coefficient rings.
-/
namespace ThinMatmul.IntegralLayers
open Lean.Grind Layer GradedExpansion WindowPower
universe u v w
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
    {h : Copies.Hom R K} {L : R} {P : Nat} {S : Type} {A : Type w}
    (fs : List (Factor h L S P))

theorem support (j : Nat) (s : S) (e : Move P) :
    (edge (cleared fs) j s e).map Prod.fst = (edge (raw fs) j s e).map Prod.fst := by
  match e with
  | [] => rfl
  | _::_::_ => rfl
  | [q] =>
    simp only [cleared,raw,edge,List.getElem?_map]
    cases fs[j]? with
    | none => rfl
    | some f =>
      cases q with
      | none => rfl
      | some i =>
        simp only [Option.map_some,Option.bind_some,Factor.raw,Factor.cleared,Row.edge,
          coeffs,List.getElem?_map,Option.map_map]
        rfl

theorem same_plan (stop : Nat → S → Bool) :
    (compile (cleared fs) stop).allow = (compile (raw fs) stop).allow ∧
    (compile (cleared fs) stop).prev = (compile (raw fs) stop).prev := by
  constructor <;> funext j s e <;> have r := support fs j s e <;> unfold compile <;>
    dsimp only <;> cases eq : edge (cleared fs) j s e <;> cases eq' : edge (raw fs) j s e <;>
      rw [eq,eq'] at r <;> simp_all

theorem same_edges (stop : Nat → S → Bool) (j : Nat) (s : S) :
    (compile (cleared fs) stop).edges j s = (compile (raw fs) stop).edges j s := by
  rw [Plan.edges,Plan.edges,(same_plan fs stop).1]

theorem same_power (j t : Nat) (s : Tuple S t) (e : Move P) :
    allowed (base (cleared fs)) j t s e = allowed (base (raw fs)) j t s e ∧
    previous (base (cleared fs)) j t s e = previous (base (raw fs)) j t s e := by
  induction t generalizing e with
  | zero => cases e <;> exact ⟨rfl,rfl⟩
  | succ t ih =>
    cases e with
    | nil => exact ⟨rfl,rfl⟩
    | cons a e =>
      obtain ⟨al,pr⟩ := ih s.2 e
      have supp := same_plan fs (fun _ _ => false)
      constructor
      · exact (congrArg (fun x => x && allowed (base (cleared fs)) j t s.2 e)
          (congrFun (congrFun (congrFun supp.1 j) s.1) [a])).trans
          (congrArg (fun x => (base (raw fs)).allow j s.1 [a] && x) al)
      · exact Prod.ext (congrFun (congrFun (congrFun supp.2 j) s.1) [a]) pr

theorem same_choices (j t : Nat) (s : Tuple S t) :
    choices (base (cleared fs)) j t s = choices (base (raw fs)) j t s := by
  have h := funext fun e => (same_power fs j t s e).1
  rw [choices,choices,h]

variable [CommRing A]

theorem law (b : Band S A) (valid : b.Law (raw fs)) : b.Law (cleared fs) := by
  intro j f hf act s
  rw [cleared,List.getElem?_map] at hf
  obtain ⟨a,step,rfl⟩ := Option.map_eq_some_iff.mp hf
  have input := valid j a.raw (by rw [raw,List.getElem?_map,step]; rfl) act s
  refine ⟨input.1,?_⟩
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  exact input.2 (x.1,x.2.raw) (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem grade (bs : List (Band S A)) (valid : Covered (raw fs) bs) :
    Covered (cleared fs) bs := by
  refine ⟨fun b hb => law fs b (valid.1 b hb),?_⟩
  intro j hj
  apply valid.2
  simpa only [raw,cleared,List.length_map] using hj

end ThinMatmul.IntegralLayers
