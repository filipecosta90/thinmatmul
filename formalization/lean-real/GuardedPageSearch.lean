import GuardedPageApply
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n n₁ n₂ N C L d q u v h w : ℕ}
theorem push_eq {ρ : ℝ} {i t : ℕ} (p : Output h w d)
    (D : Flat.Entry n) (cert : D.Valid i C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hl : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (par : WideList.Parameters n (Φ n) q t i)
    (a b u v : ℕ)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*D.x^t*u ∧ b ≤ w*D.y^t*v) :
    push (C:=C) p (D.integer cert hn hc par) (D.build cert hn hc hl lo hi par).valid.fits a b u v good =
      p.append (D.build cert hn hc hl lo hi par) a b u v good := by
  simp only [push,Output.append,Flat.Entry.build]

theorem onRow_eq {ρ : ℝ} {i t : ℕ} (D : Flat.Entry n) (cert : D.Valid i C L ρ)
    (proof : ∃ y, D.Valid i C L y)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hl : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (par : WideList.Parameters n (Φ n) q t i)
    (a b u v : ℕ) (tail : Unit → Option (Output h w d)) :
    onRow D proof hn hc par a b u v tail =
      let r := D.build cert hn hc hl lo hi par
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v then
        (tail ()).map (fun f => f.append r a b u v good)
      else none := by
  simp only [onRow,Flat.actual_eq D cert proof hn hc par]
  have eq : (q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*D.x^t*u ∧ b ≤ w*D.y^t*v) ↔
      (q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*(D.build cert hn hc hl lo hi par).F.x*u ∧
        b ≤ w*(D.build cert hn hc hl lo hi par).F.y*v) := Iff.rfl
  by_cases good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*D.x^t*u ∧ b ≤ w*D.y^t*v
  · rw [dite_eq_left good,dite_eq_left (eq.mp good)]
    exact congrArg (fun f : Output h w d → Output a b (d+1) => (tail ()).map f)
      (funext fun p => push_eq p D cert hn hc hl lo hi par a b u v good)
  · rw [dite_eq_right good,dite_eq_right (mt eq.mpr good)]

theorem usePages_eq (N : ℕ) (A : ℝ) (e : A = catalogCost L C)
    (p : Station n C L) (t t' : Runtime d) (a b : ℕ) (xs : List Entry)
    (size : 2^(n*q) ≤ 8*N) (tail : t h w xs = t' h w xs) :
    usePages (store N p) t a b ((q,u,v,h,w)::xs) =
      extend (rated A e p) t' a b ((q,u,v,h,w)::xs) := by
  subst A
  have ok : n*q ≤ (8*N).log2 := by
    have m := cheap_iff.mpr size
    simp only [cheap,decide_eq_true_eq] at m
    exact m.2
  simp only [usePages,extend,ok,↓reduceDIte,rated,Station.packed,tail]
  by_cases hq : Φ n ≤ q
  · simp only [hq,↓reduceDIte,store,Flat.truncate_row,Flat.index_selected]
    exact onRow_eq _ ((Flat.flatten_valid p.cat).rows _) _ p.cat.large
      p.cat.time p.cat.reserve p.cat.lo p.cat.hi (parameters p.cat.large hq)
      a b u v (fun _ => t' h w xs)
  · simp only [hq,↓reduceDIte]

end ThinMatmul.Cascade.Compile.Guarded
