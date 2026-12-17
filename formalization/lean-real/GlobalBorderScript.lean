import GlobalBorderPair
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
open Dyad Tail
variable {n a b s r : ℕ} {l : List Dyadic.Pair} {jobs : Jobs} {v : Box}


theorem coupled {p : Dyadic.Pair} (hp : p.Valid) (small : p.u ≤ r) (j : Bool)
    {t : Track s} {code : List Tail.Move}
    (ready : Matches t r code) (fit : RightSize (t.v 0) p.after) :
    ∃ b : Track (s+2), RightSize (b.v 0) p.before ∧ b.v (s+2) = t.v s ∧
      Matches b r (first (Dyadic.frac ℝ p) :: last j (Dyadic.frac ℝ p) :: code) := by
  have hv := t.pos 0 (by omega)
  obtain ⟨step,_,_,hf,hl⟩ := p.moves hp
  have dv : dim (t.v 0) = 2*p.after := by
    obtain ⟨h,g⟩ := fit
    unfold dim
    omega
  have dl : (2*p.u-2)*p.h = dim (t.v 0) := by
    rw [dv,Dyadic.Pair.after,←mul_assoc,show 2*(p.u-1)=2*p.u-2 by omega]
  obtain ⟨ht,hu,_⟩ := Dyadic.frac_spec (K:=ℝ) hp
  obtain ⟨a,b,c,d⟩ := Gains.probabilities ht hu
  let z := Dyadic.frac ℝ p
  let q : t.Push := ⟨aim (some j),Gains.B z (1/2),2*p.u-2,p.h,
    by rw [(reference _).2]; exact ⟨c.le,d.le⟩,hl,dl⟩
  have eq : (t.load q).v 0 = bump (t.v 0) (aim (some j)) p.h := rfl
  have mid : (t.load q).v 0 0 + p.h + 1 = (t.load q).v 0 1 + (t.load q).v 0 2 ∧
      (t.load q).v 0 0 = p.after := by
    obtain ⟨u,w⟩ := fit
    rw [eq]
    cases j <;> simp [bump,aim] <;> omega
  have m : Matches (t.load q) r (last j z::code) := ready.push q
    ⟨rfl,rfl,last_inv hp,show 2*p.u-2 ≤ 2*r by omega,mid.1⟩
  have e : (2*p.u-1)*p.h = dim ((t.load q).v 0) := by
    rw [eq,dim_bump hv,←dl,show 2*p.u-1=2*p.u-2+1 by omega,Nat.succ_mul]
  let w : (t.load q).Push := ⟨0,Gains.A z (1/2),2*p.u-1,p.h,
    by rw [(reference _).1];exact ⟨a.le,b.le⟩,hf,e⟩
  have left : RightSize (((t.load q).load w).v 0) p.before := by
    change RightSize (bump ((t.load q).v 0) 0 p.h) p.before
    simp [RightSize,bump]; omega
  refine ⟨_,left,rfl,m.push w ⟨rfl,rfl,?_,show 2*p.u-1 ≤ 2*r by omega,?_⟩⟩
  · change Gains.A (Dyadic.frac ℝ p) (1/2) * (((2*p.u-1:ℕ):ℝ)+0) = 1
    simpa only [add_zero] using first_inv hp
  · simpa only [first,ite_true,add_zero] using left.2

theorem joined (p : Dyadic.Path l a b) (h : jobs.map Prod.fst = Dyadic.times ℝ l)
    (small : ∀ q ∈ l, q.u ≤ r) {t : Track s} {code : List Tail.Move}
    (ready : Matches t r code) (fit : RightSize (t.v 0) a) :
    ∃ m, ∃ u : Track m, RightSize (u.v 0) b ∧ u.v m = t.v s ∧
      Matches u r (moves jobs ++ code) := by
  induction p generalizing jobs s code with
  | nil a =>
    have hj : jobs = [] := by simpa [Dyadic.times] using h
    subst jobs
    exact ⟨s,t,fit,rfl,ready⟩
  | @cons p l M ok tail ih =>
    cases jobs with
    | nil => simp [Dyadic.times] at h
    | cons j jobs =>
      obtain ⟨u,i⟩ := j
      simp only [Dyadic.times,List.map_cons,List.cons.injEq] at h
      obtain ⟨rfl',h⟩ := h
      subst u
      obtain ⟨w,fit',end',next⟩ := coupled ok (small p (by simp)) i ready fit
      obtain ⟨m,v,first',last',hit⟩ := ih h (fun q hq => small q (by simp [hq])) next fit'
      refine ⟨m,v,first',last'.trans end',?_⟩
      rw [moves,List.append_assoc]
      exact hit

theorem script (p : Dyadic.Path l a b) (h : jobs.map Prod.fst = Dyadic.times ℝ l)
    (small : ∀ q ∈ l, q.u ≤ r) (pos : ∀ i, 0 < v i) (fit : RightSize v a) :
    ∃ t : Track (moves jobs).length,
      RightSize (t.v 0) b ∧ t.v (moves jobs).length = v ∧ Matches t r (moves jobs) := by
  have w : Matches (Track.blank v pos) r [] := ⟨rfl,by simp⟩
  obtain ⟨m,t,first',last',hit⟩ := joined p h small w fit
  rw [List.append_nil] at hit
  have := hit.length
  subst m
  exact ⟨t,first',last',hit⟩

end ThinMatmul.Border.Global
