import ResidueApplication

/-! Recover the prime power annotation from the size of each axis.
This only inspects integer dimensions and the computed factor list.
At size one every power of either matrix is the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open SmoothOrders (orders)
open Initial
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h : ℕ} {hm : 0 < M}

def options (hm : 0 < M) : List (Part M) :=
  let l := Digits.factor M hm
  l.out.1.attach.flatMap fun q =>
    (List.finRange (q.val.a+1)).map fun b =>
      ⟨q.val,((congrArg (fun s : List Fourier.Order => q.val ∈ s) l.ok).mp q.property),b.val,Nat.le_of_lt_succ b.isLt⟩

theorem member (hm : 0 < M) (p : Part M) : p ∈ options hm := by
  have mem : p.q ∈ (Digits.factor M hm).out.1 := by rw [(Digits.factor M hm).ok]; exact p.chosen
  unfold options
  exact List.mem_flatMap.mpr ⟨⟨p.q,mem⟩,List.mem_attach _ _,
    List.mem_map.mpr ⟨⟨p.b,Nat.lt_succ_of_le p.le⟩,List.mem_finRange _,rfl⟩⟩

theorem unique {p q : Part M} (e : p.size = q.size) (large : 1 < p.size) : p = q := by
  have eqp : p.q.p = q.q.p := by
    by_contra ne
    have c := Fourier.coprime p q ne
    rw [← e,Nat.coprime_self] at c
    omega
  have same : p.q = q.q := by
    obtain ⟨a,_,ea⟩ := List.mem_map.mp (show p.q ∈ orders M from p.chosen)
    obtain ⟨b,_,eb⟩ := List.mem_map.mp (show q.q ∈ orders M from q.chosen)
    rw [← ea,← eb] at eqp ⊢
    exact congrArg SmoothOrders.maximal (Subtype.ext eqp)
  have eqb : p.b = q.b := by
    unfold Fourier.Part.size at e
    rw [← eqp] at e
    exact (Nat.pow_right_injective p.q.prime.1) e
  cases p
  cases q
  simp_all

def choose (hm : 0 < M) (w : ℕ) :=
  (options hm).find? (fun p => decide (p.size = w))

theorem chosen (hm : 0 < M) (p : Part M) (large : 1 < p.size) :
    choose hm p.size = some p := by
  unfold choose
  cases e : (options hm).find? (fun q => decide (q.size = p.size)) with
  | none => simpa using List.find?_eq_none.mp e p (member hm p)
  | some q =>
    have b := List.find?_some e
    have eq : q.size = p.size := of_decide_eq_true b
    exact congrArg some (unique eq.symm large).symm

theorem singleton (hm : 0 < M) (p : Part M) (e : p.size = 1)
    (back : Bool) (n : ℕ) (i j : Fin p.size) : (iterate p back n i j).eval hm = 1 := by
  have reci : (reciprocal p).eval hm = 1 := by
    rw [reciprocal_eq,unitPart,e,Nat.div_one]
    exact unit hm
  have one : (int (M:=M) 1).eval hm = 1 := by
    rw [eval,(tower M).D.embed_one,(extension hm).h.one]
  match n with
  | 0 =>
    have ij : i = j := Fin.ext (by omega)
    rw [iterate,ite_eq_left ij,one]
  | 1 =>
    have z : j.val = 0 := by omega
    have r : (rootPower p 0).eval hm = 1 := by
      rw [eval,Lean.Grind.Semiring.pow_zero,(extension hm).h.one]
    rw [iterate]
    split
    · erw [eval,reci,z,mul_zero,r,Lean.Grind.Semiring.mul_one]
    · rw [z,mul_zero,r]
  | n+2 =>
    erw [iterate,eval,singleton hm p e back n (Fourier.J i) j,Lean.Grind.Semiring.mul_one]
    split
    · exact reci
    · simpa [e] using one

def ident (M h : ℕ) := amplify (.int (M:=M) 1) h

def pick (hm : 0 < M) (h w : ℕ) (back : Bool) (n i j : ℕ) : Expr M :=
  if 1 < w then
    match choose hm w with
    | some p =>
      if v : i < p.size ∧ j < p.size then cleared p back n h ⟨i,v.1⟩ ⟨j,v.2⟩ else ident M h
    | none => ident M h
  else ident M h

def Represents (hm : 0 < M) (h : ℕ) (a : Expr M) (x : K hm) : Prop :=
  a.size ≤ axisSize M h ∧ a.eval hm = (M:K hm)^h * x

theorem ident_ok (hm : 0 < M) (h : ℕ) : Represents hm h (ident M h) 1 := by
  constructor
  · have b := size_amplify (.int (M:=M) 1) h
    have e : (int (M:=M) 1).size = 1 := by simp [size]
    unfold axisSize ident
    omega
  · rw [ident,amplify_eq,eval,(tower M).D.embed_one,(extension hm).h.one]

theorem pick_ok (hm : 0 < M) (p : Part M) (back : Bool) {n : ℕ} (le : n ≤ h)
    (i j : Fin p.size) :
    Represents hm h (pick hm h p.size back n i.val j.val) (term hm p back n i j) := by
  unfold pick
  by_cases large : 1 < p.size
  · rw [ite_eq_left large,chosen hm p large]
    simp only [i.isLt,j.isLt,and_self,↓reduceDIte]
    exact ⟨clear_size p back le i j hm,by rw [cleared,amplify_eq,iterate_eq]; rfl⟩
  · rw [ite_eq_right large]
    have pos : 0 < p.size := Nat.pow_pos p.q.prime_pos
    have eq : term hm p back n i j = 1 :=
      (iterate_eq hm p back n i j).symm.trans (singleton hm p (by omega) back n i j)
    rw [eq]
    exact ident_ok _ _

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
