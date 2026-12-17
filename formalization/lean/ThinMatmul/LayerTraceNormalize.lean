import ThinMatmul.LayerTrace

/-!
# Absorbing masks and removing empty tensor powers

Every pass exposes one extra output name as a default address. It
aliases an existing slot. If the tensor has no digits, a one-letter
identity matrix implements the same mask and does not increase the
unpadded volume. If a positive tensor power has order zero there are
no outputs and only its default address is required.
-/

namespace ThinMatmul.Layer.Pass
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
universe u
variable {K : Type u} [Field K] {I J L T : Type} {W P A : Nat}

def mask (a : Pass K J L) (f : J → Option I) (base : I) : Pass K I L where
  T := a.T
  enumeration := a.enumeration
  base := a.base
  p := a.p
  d := a.d
  m := a.m
  M := a.M
  place := a.place
  inj := a.inj
  keep y i := a.keep y i && (f (a.source y i)).isSome
  source y i := (f (a.source y i)).getD base
  pick := a.pick

theorem mask_eval (a : Pass K J L) (f : J → Option I) (base : I) (v : I → K) :
    (a.mask f base).eval v = a.eval (Trace.read f v) := by
  funext j
  apply total_congr
  intro i _
  simp only [mask,Trace.read]
  have e (b : Bool) (q : Option I) :
      (if b && q.isSome then v (q.getD base) else 0) =
        (if b then (q.map v).getD 0 else 0) := by cases b <;> cases q <;> rfl
  exact congrArg (_ * ·) (e _ _)

def defaultSlot (a : Pass K I J) (hp : 0 < a.p) : Pass K I (Option J) where
  T := a.T
  enumeration := a.enumeration
  base := a.base
  p := a.p
  d := a.d
  m := a.m
  M := a.M
  place := a.place
  inj := a.inj
  keep := a.keep
  source := a.source
  pick j := (j.map a.pick).getD (a.base,fun _ => ⟨0,hp⟩)

def scalar [DecidableEq T] (s : Schedule T) (base : T) (keep : T → Bool)
    (f : T → I) (g : J → T) : Pass K I (Option J) where
  T := T
  enumeration := s
  base := base
  p := 1
  d := 1
  m := 1
  M := Power.evaluation (fun _ => 0) (fun i j _ => Fin.ext (by omega))
  place _ := id
  inj _ := fun _ _ e => e
  keep y _ := keep y
  source y _ := f y
  pick j := ((j.map g).getD base,fun _ => 0)

theorem scalar_eval [DecidableEq T] (s : Schedule T) (base : T) (keep : T → Bool)
    (f : T → I) (g : J → T) (v : I → K) (j : J) :
    (scalar s base keep f g).eval v (some j) = if keep (g j) then v (f (g j)) else 0 := by
  have size : (indices (Schedule.fin 1) 1).length = 1 := by simp [indices_size]
  obtain ⟨x,e⟩ := List.length_eq_one_iff.mp size
  simp [eval,scalar,e,Power.evaluation,Vandermonde.V,prod,List.ofFn_succ,
    Semiring.pow_zero,Semiring.one_mul,Semiring.add_zero]
  rfl

theorem zero_eval (a : Pass K I J) (hd : a.d = 0) (v : I → K) (j : J)
    (x : Word a.d (Fin a.m)) :
    a.eval v j = if a.keep (a.pick j).1 x then v (a.source (a.pick j).1 x) else 0 := by
  have sz : (indices (Schedule.fin a.m) a.d).length = 1 := by rw [indices_size,hd,Nat.pow_zero]
  obtain ⟨y,e⟩ := List.length_eq_one_iff.mp sz
  have same : y = x := funext fun i => False.elim (by have := i.isLt; omega)
  subst y
  have one (f : Fin a.d → K) : prod f = 1 := by
    have nil : List.ofFn f = [] := List.eq_nil_of_length_eq_zero (by simp [hd])
    rw [prod,nil,List.prod_nil]
  simp [eval,e,one,Semiring.one_mul,Semiring.add_zero]

theorem normalize (a : Pass K I J) (base : I) (hw : 0 < W) (hp : 0 < P)
    (ha : 0 < A) (h : a.Small W P A) :
    ∃ b : Pass K I (Option J), b.Small W P A ∧ 0 < b.d ∧
      ∀ v j, b.eval v (some j) = a.eval v j := by
  by_cases d : a.d = 0
  · let x : Word a.d (Fin a.m) := fun i => False.elim (by have := i.isLt; omega)
    let b := scalar (K := K) a.enumeration a.base (fun y => a.keep y x)
      (fun y => a.source y x) (fun j => (a.pick j).1)
    refine ⟨b,⟨hw,hp,?_⟩,Nat.zero_lt_one,fun v j => ?_⟩
    · have ht := h.2.2
      rw [d,Nat.pow_zero] at ht
      exact ht
    · exact (scalar_eval ..).trans (a.zero_eval d v j x).symm
  · by_cases p : 0 < a.p
    · exact ⟨a.defaultSlot p,h,by change 0 < a.d; omega,fun _ _ => rfl⟩
    · let b := scalar (K := K) (Schedule.fin 1) 0 (fun _ => false) (fun _ => base)
        (fun _ : J => 0)
      refine ⟨b,⟨hw,hp,ha⟩,Nat.zero_lt_one,?_⟩
      intro _ j
      have := ((a.pick j).2 ⟨0,by omega⟩).isLt
      omega

end ThinMatmul.Layer.Pass
