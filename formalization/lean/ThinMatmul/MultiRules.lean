import ThinMatmul.MultiParallel

/-! Restriction rules used when the reader and held legs change roles.
Each proof constructs all three matrices of the new restriction. -/
namespace ThinMatmul.MultiTensor
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.PacketRecovery
universe u
variable {K : Type u} [CommRing K] {A B C D : Tensor K} {I J : Type}

def Tensor.cycle (A : Tensor K) : Tensor K :=
  ⟨A.Y,A.Z,A.X,A.ys,A.zs,A.xs,fun i j k => A.coeff k i j⟩

def Tensor.mirror (A : Tensor K) : Tensor K :=
  ⟨A.X,A.Z,A.Y,A.xs,A.zs,A.ys,fun i j k => A.coeff i k j⟩

def Maps.cycle (f : Maps A B) : Maps A.cycle B.cycle :=
  ⟨f.right,f.out,f.left⟩

def Maps.mirror (f : Maps A B) : Maps A.mirror B.mirror :=
  ⟨f.left,f.out,f.right⟩

theorem Tensor.cycle_form (T : Tensor K) (a : T.X → K) (b : T.Y → K) (c : T.Z → K) :
    T.cycle.form b c a = T.form a b c := by
  let f := fun i j k => T.coeff i j k * (a i * b j * c k)
  change _ = sumOn T.xs (fun i => sumOn T.ys (fun j => sumOn T.zs (f i j)))
  rw [packet_swap (fun i j => sumOn T.zs (f i j))]
  apply congr_sum
  intro j _
  rw [packet_swap (fun i k => f i j k)]
  apply congr_sum
  intro k _
  apply congr_sum
  intro i _
  change T.coeff i j k * (b j * c k * a i) = f i j k
  unfold f
  grind

theorem Tensor.mirror_form (T : Tensor K) (a : T.X → K) (b : T.Y → K) (c : T.Z → K) :
    T.mirror.form a c b = T.form a b c := by
  unfold Tensor.form
  apply congr_sum
  intro i _
  rw [packet_swap (fun j k => T.coeff i j k * (a i * b j * c k))]
  apply congr_sum
  intro k _
  apply congr_sum
  intro j _
  change T.coeff i j k * (a i * c k * b j) = _
  grind

theorem Maps.Valid.cycle {f : Maps A B} (hf : f.Valid) : f.cycle.Valid :=
  fun i hi j hj k hk => (A.cycle_form (f.left k) (f.right i) (f.out j)).trans
    (hf k hk i hi j hj)

theorem Maps.Valid.mirror {f : Maps A B} (hf : f.Valid) : f.mirror.Valid :=
  fun i hi j hj k hk => (A.mirror_form (f.left i) (f.right k) (f.out j)).trans
    (hf i hi k hk j hj)

structure Restriction (A B : Tensor K) where
  maps : Maps A B
  valid : maps.Valid

namespace Restriction
def thenDo (f : Restriction A B) (g : Restriction B C) : Restriction A C :=
  ⟨f.maps.comp g.maps, f.valid.comp g.valid⟩

def parallel (f : Restriction A B) (g : Restriction C D) :
    Restriction (A.prod C) (B.prod D) := ⟨_,f.valid.prod g.valid⟩

def cycle (f : Restriction A B) : Restriction A.cycle B.cycle := ⟨_,f.valid.cycle⟩
def mirror (f : Restriction A B) : Restriction A.mirror B.mirror := ⟨_,f.valid.mirror⟩

def pass [DecidableEq A.X] [DecidableEq A.Y] [DecidableEq A.Z]
    (nd : A.Distinct) : Restriction A A := ⟨_,identity nd⟩

def keep [DecidableEq C.X] [DecidableEq C.Y] [DecidableEq C.Z]
    (f : Restriction A B) (nd : C.Distinct) : Restriction (A.prod C) (B.prod C) :=
  f.parallel (pass nd)
end Restriction

abbrev diag (K : Type u) [CommRing K] {I : Type} [DecidableEq I] (l : List I) : Tensor K :=
  ⟨I,I,I,l,l,l,fun i j k => delta i j * delta i k⟩

theorem diag_form [DecidableEq I] (l : List I) (nd : l.Nodup) (a b c : I → K) :
    (diag K l).form a b c = sumOn l (fun i => a i * b i * c i) := by
  unfold Tensor.form
  apply congr_sum
  intro i hi
  refine Eq.trans ?_ (pick l nd i hi (fun j => a i * b j * c i))
  apply congr_sum
  intro j _
  refine Eq.trans ?_ (pick l nd i hi (fun k => delta i j * (a i * b j * c k)))
  apply congr_sum
  intro k _
  change (delta i j : K) * delta i k * (a i * b j * c k) = _
  grind

/-- Rank data retain the actual linear forms on each input. -/
structure Rank (A : Tensor K) where
  Wire : Type
  eq : DecidableEq Wire
  wires : List Wire
  distinct : wires.Nodup
  formula : @Restriction K _ (@diag K _ Wire eq wires) A

namespace Rank
def terms (r : Rank A) := r.wires.length
def restrict (r : Rank A) (f : Restriction A B) : Rank B :=
  ⟨r.Wire,r.eq,r.wires,r.distinct,r.formula.thenDo f⟩

theorem unchanged (r : Rank A) (f : Restriction A B) :
    (r.restrict f).terms = r.terms := rfl

def direct [DecidableEq I] (l : List I) (nd : l.Nodup) : Rank (diag K l) :=
  ⟨I,inferInstance,l,nd,Restriction.pass nd_and⟩
where nd_and : (diag K l).Distinct := ⟨nd,nd,nd⟩

theorem delta_pair [DecidableEq I] [DecidableEq J] (i j : I × J) :
    (delta i j : K) = delta i.1 j.1 * delta i.2 j.2 := by
  by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;>
    simp [delta,Prod.ext_iff,a,b,Semiring.zero_mul,Semiring.mul_zero,Semiring.one_mul]

def prod (r : Rank A) (s : Rank B) : Rank (A.prod B) := by
  letI := r.eq
  letI := s.eq
  let u := r.formula.parallel s.formula
  let l := PackedDigit.cross r.wires s.wires
  have nd : l.Nodup := PackedDigit.cross_nodup r.distinct s.distinct
  have hd : (diag K l).Distinct := ⟨nd,nd,nd⟩
  let p : Restriction (diag K l) ((diag K r.wires).prod (diag K s.wires)) :=
    ⟨route _ _ id id id,route_valid (B := (diag K r.wires).prod (diag K s.wires)) hd id id id (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (by
        intro i _ j _ k _
        change r.Wire × s.Wire at i j k
        change (delta i j : K) * delta i k =
          (delta i.1 j.1 * delta i.1 k.1) * (delta i.2 j.2 * delta i.2 k.2)
        rw [delta_pair i j,delta_pair i k]
        grind)⟩
  exact ⟨_,inferInstance,l,nd,p.thenDo u⟩

theorem terms_prod (r : Rank A) (s : Rank B) : (r.prod s).terms = r.terms*s.terms :=
  PackedDigit.cross_length ..

end Rank
end ThinMatmul.MultiTensor
