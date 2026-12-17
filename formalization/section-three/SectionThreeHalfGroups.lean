import SectionThreeHalfRun
import SectionThreeGroupRule
/-! Split the one dyadic root into groups whose budgets are controlled
by elapsed intervals. No interpolation is restarted at these boundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired
open ThinMatmul.Dyadic
open Tail.Toss (length)
open Global (region)
variable {n s u T L N : ℕ} {a : Tail.Jobs} {l : List ℕ}

theorem duration (u n : ℕ) :
    length (times ℝ (Dyadic.schedule u n)) = n := by
  obtain ⟨bs,s,e,h⟩ := Tail.Toss.partition u n
  have tot : (bs.flatten.map Occupancy.duration).sum = (bs.length:ℝ) := by
    clear s e
    induction bs with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatten_cons,List.map_append,List.sum_append,(h t (by simp)).2.1,
        ih (fun b hb => h b (by simp [hb])),List.length_cons,Nat.cast_succ,add_comm]
  rw [s,e,List.map_reverse,List.sum_reverse] at tot
  exact tot

theorem split (L : ℕ)
    (jobs : a.map Prod.fst = times ℝ (Dyadic.schedule u n))
    (top : n≤N) (h : (l.sum = n ∧ ∀ p t j, l = p++j::t → T*j ≤ T*(L+1)+(s+p.sum))) :
    ∃ g : Chunks, Groups (2*2^u) 1 (2^n) g ∧ code g = Tail.moves a ∧
      g.length = l.length ∧ ∀ p b J t, g = p ++ (b,J)::t →
        (Tail.moves b).length ≤ 2*(N*2^u) ∧ 4*L ≤ J ∧
        ∃ v z : Tail.Jobs, a = z ++ v ∧ code p = Tail.moves v ∧
          ∃ e : ℕ, length (v.map Prod.fst) = e ∧ e ≤ n ∧
            T*J ≤ T*(4*L+1)+(s+e) := by
  induction l generalizing s n a with
  | nil =>
    have e : n=0 := h.1.symm
    subst n
    simp [times,Dyadic.schedule] at jobs
    subst a
    exact ⟨[],.nil _,rfl,rfl,by simp⟩
  | cons j l ih =>
    let k := l.sum
    have eq : k+j=n := by rw [←h.1,List.sum_cons,Nat.add_comm]
    have hs : T*j ≤ T*(L+1)+s := by simpa using h.2 [] l j rfl
    have tail : l.sum = k ∧ ∀ p t i, l = p++i::t → T*i ≤ T*(L+1)+(s+j+p.sum) := by
      refine ⟨rfl,?_⟩
      intro p t i e
      have y := h.2 (j::p) t i (by rw [List.cons_append,e])
      rw [List.sum_cons] at y
      omega
    have full : a.map Prod.fst = times ℝ (Dyadic.schedule u k) ++ times ℝ (region u k j) := by
      rw [jobs,←eq,Global.region_split,times,times,times,List.map_append]
    obtain ⟨z,v,app,old,new⟩ := Global.separate_jobs full
    have dv : length (v.map Prod.fst) = j := by
      have e := duration u (k+j)
      rw [Global.region_split,times,List.map_append] at e
      have d := duration u k
      unfold length at *
      rw [List.map_append,List.sum_append,Nat.cast_add] at e
      rw [new]
      unfold times at d ⊢; rw [d] at e;exact add_left_cancel e
    obtain ⟨g,parts,cg,lg,bounds⟩ := ih old (by omega) tail
    obtain ⟨len,hi⟩ := Global.region_bound (u:=u) (show k+j ≤ N by omega)
    let J := max (4*L) j
    have amount : (v.map Prod.fst).sum ≤ (J:ℝ) := by
      rw [new]; exact (Global.region_sum ..).trans (Nat.cast_le.mpr (show j≤J by unfold J;omega))
    refine ⟨(v,J)::g,?_,?_,by simp [lg],?_⟩
    · have r := Groups.cons (Global.region_path u k j) new hi amount parts
      rw [eq] at r
      exact r
    · rw [app,Global.moves_add,←cg];rfl
    intro p b i t f
    cases p with
    | nil =>
      simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at f
      rcases f with ⟨⟨rfl,rfl⟩,rfl⟩
      refine ⟨?_,by unfold J;omega,[],a,by simp,rfl,0,by simp [length],Nat.zero_le _,?_⟩
      · have z := congrArg List.length new
        simp only [times,List.length_map] at z
        rw [Global.moves_size,z]
        exact Nat.mul_le_mul_left _ len
      · have b := Nat.mul_le_mul_left T (show L+1 ≤ 4*L+1 by omega)
        have c := Nat.mul_le_mul_left T (show 4*L ≤ 4*L+1 by omega)
        unfold J
        rcases le_total (4*L) j with e|e
        · rw [max_eq_right e];omega
        · rw [max_eq_left e];omega
    | cons y p =>
      rw [List.cons_append,List.cons.injEq] at f
      obtain ⟨size,lo,v',z',az,pv,e,dv',en,cap⟩ := bounds p b i t f.2
      refine ⟨size,lo,v'++v,z',by rw [app,az,List.append_assoc],?_,e+j,?_,by omega,by omega⟩
      · rw [← f.1, Global.moves_add,←pv];rfl
      · rw [List.map_append,Nat.cast_add]
        unfold length at *
        rw [List.map_append,List.sum_append,dv',dv]

end ThinMatmul.Border.Grow.Half
end
