import StraightBuild

namespace ThinMatmul.Straight.Bilinear
variable {a b c i j k : Nat}

/-- A transport whose only runtime decisions are comparisons of dimensions.
The wire type still supports equality after orientation. -/
structure Oriented (a b c r w : Nat) where
  program : MM a b c
  eq : DecidableEq program.W
  ok : program.Correct
  terms : program.products = r
  bound : program.work ≤ w

def orient (P : MM a b c) [de : DecidableEq P.W] (ok : P.Correct)
    (p : [i,j,k].Perm [a,b,c]) : Oriented i j k P.products (a*c + 2*P.work) := by
  have h := p.mem_iff.mp (show i ∈ [i,j,k] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  by_cases ia : i = a
  · subst i
    have yz := perm_two p.cons_inv
    by_cases jb : j = b
    · have eq : k = c := by omega
      subst j k
      exact ⟨P,de,ok,rfl,by omega⟩
    · have jc : j = c := by omega
      have kb : k = b := by omega
      subst j k
      have q := P.reorient_spec ok
      exact ⟨P.reorient,de,q.1,q.2.1,q.2.2⟩
  by_cases ib : i = b
  · subst i
    have yz := perm_two (p.trans (List.Perm.swap b a [c])).cons_inv
    by_cases jc : j = c
    · have ka : k = a := by omega
      subst j k
      have q := P.reorient_spec ok
      have v := P.reorient.flipCode_spec q.1
      exact ⟨_,de,v.1,v.2.1.trans q.2.1,by rw [v.2.2];exact q.2.2⟩
    · have ja : j = a := by omega
      have kc : k = c := by omega
      subst j k
      letI : DecidableEq P.flipCode.W := de
      have v := P.flipCode_spec ok
      have q := P.flipCode.reorient_spec v.1
      have w := P.flipCode.reorient.flipCode_spec q.1
      exact ⟨P.flipCode.reorient.flipCode,de,w.1,w.2.1.trans (q.2.1.trans v.2.1),by
        rw [w.2.2,Nat.mul_comm a c,← v.2.2];exact q.2.2⟩
  have ic : i = c := by omega
  subst i
  have q := p.trans ((List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b]))
  have yz := perm_two q.cons_inv
  have v := P.flipCode_spec ok
  by_cases jb : j = b
  · have ka : k = a := by omega
    subst j k
    exact ⟨P.flipCode,de,v.1,v.2.1,by rw [v.2.2];omega⟩
  · have ja : j = a := by omega
    have kb : k = b := by omega
    subst j k
    letI : DecidableEq P.flipCode.W := de
    have w := P.flipCode.reorient_spec v.1
    exact ⟨P.flipCode.reorient,de,w.1,w.2.1.trans v.2.1,by
      rw [Nat.mul_comm a c,← v.2.2]; exact w.2.2⟩

def permuteCode (P : MM a b c) [DecidableEq P.W] (ok : P.Correct)
    (p : [i,j,k].Perm [a,b,c]) : MM i j k := (P.orient ok p).program

theorem permuteCode_spec (P : MM a b c) [DecidableEq P.W] (ok : P.Correct)
    (p : [i,j,k].Perm [a,b,c]) :
    let Q := P.permuteCode ok p
    Q.Correct ∧ Q.products = P.products ∧ Q.work ≤ a*c + 2*P.work :=
  ⟨(P.orient ok p).ok,(P.orient ok p).terms,(P.orient ok p).bound⟩

end ThinMatmul.Straight.Bilinear
