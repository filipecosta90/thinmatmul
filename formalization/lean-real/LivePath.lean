import Adaptive
import LiveChains

/-! The three runs use a common choice of widths. Their paid copy
counts and padded area depend only on the original three traces. -/
namespace ThinMatmul.LiveCap
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools Plan Group Pooled)
open PackedFourier (Ticket)
open BlockVariance (parts)
open RunClock (Counts State)
open ClockPlan (Route At finish Stable)
open ZeroTilt (pairs tags tag expected)
open Adaptive (cfg)
noncomputable section
variable {plain : Bool}

variable {s n d : ℕ} {a : RunClock.Config} {c : Counts} {z : Adaptive}
  {w : State s c} {F G : Shapes s}
  {ls us vs : List (List ℕ)} {b : List ℕ}
open MultiState (Shape Split rootX)
open PackedFourier (Chain live trace)
open ZeroTilt (Aligneds SizedTickets)
open PackedBranch (batches)
open BudgetTransfer (traces firstRanks Packed)
open SingleRun (Three)
variable {m t : ℕ} {u : Edge}

def Certified (z : Adaptive) (n : ℕ) (ts : List Ticket) (F G : Shapes m) :=
  ∃ p : Chain m n ts F G, Timed z p

def logTrace (hn : 257 ≤ n) (z : Adaptive) (s : ℕ) :=
  (cfg n z).runTrace hn (z.hm n) s (firstRanks _)

theorem one_run (hn : 257 ≤ n) (top : u.h = n)
    (route : Land (cfg n z) (region n) u last) (hs : 0 < s)
    (π : Split m s t) (E : Shapes t) :
    ∃ (ts : List Ticket) (G : Shapes s), live G ∧ Aligneds (logTrace hn z s) ts ∧
      trace ts = (logTrace hn z s).lists ∧ SizedTickets n ts ∧
      Certified z n ts (π.join (fun _ => rootX u.y u.z) E) (π.join G E) := by
  have origin : pose (RunClock.start s) u = (fun _ => rootX u.y u.z) := by
    funext i
    simp [pose,RunClock.start]
  obtain ⟨ts,G,g,r,q,S,h⟩ := assembled hn hs (logTrace hn z s) π E
    (ls:=(mesh n).reverse) route top.le (RunClock.start s)
    (fun _ h => List.mem_reverse.mp h) (logged hn _)
  rw [← origin]
  exact ⟨ts,G,g,r,q,S,h⟩

private abbrev Division (m a b c : ℕ) := ((Fin a ⊕ Fin b ⊕ Fin c) ≃ Fin m)

section
variable {a b c : ℕ}

private def split (e : Division m a b c) : Split m a (b+c) :=
  let f := (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv.symm).trans e
  ⟨f,f.symm,f.symm_apply_apply,f.apply_symm_apply⟩

private def remain (g : Shapes b) (h : Shapes c) : Shapes (b+c) :=
  fun u => Sum.elim g h (finSumFinEquiv.symm u)

private def together (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :=
  fun u => Sum.elim f (Sum.elim g h) (e.symm u)

private def rotate (e : Division m a b c) : Division m b c a :=
  ((Equiv.sumAssoc (Fin b) (Fin c) (Fin a)).symm.trans (Equiv.sumComm _ _)).trans e

private theorem split_eq (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :
    (split e).join f (remain g h) = together e f g h := by
  funext u
  simp only [Split.join,split,together,Equiv.symm_trans_apply]
  cases e.symm u with
  | inl i => rfl
  | inr i =>
    change Sum.elim g h (finSumFinEquiv.symm (finSumFinEquiv i)) = Sum.elim g h i
    rw [Equiv.symm_apply_apply]

private theorem rotate_eq (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :
    together (rotate e) g h f = together e f g h := by
  funext u
  simp only [together,rotate,Equiv.symm_trans_apply]
  rcases e.symm u with _|(_|_) <;> rfl

private theorem alive (e : Division m a b c) {f : Shapes a} {g : Shapes b} {h : Shapes c}
    (hf : live f) (hg : live g) (hh : live h) : live (together e f g h) := by
  intro u
  unfold together
  rcases e.symm u with i|(i|i)
  · exact hf i
  · exact hg i
  · exact hh i

private theorem identical (e : Division m a b c) (x : Shape) :
    together e (fun _ => x) (fun _ => x) (fun _ => x) = (fun _ => x) := by
  funext u
  unfold together
  rcases e.symm u with _|(_|_) <;> rfl

private theorem run_first (e : Division m a b c) (hn : 257 ≤ n) (top : u.h = n)
    (route : Land (cfg n z) (region n) u last)
    (hs : 0 < a) (g : Shapes b) (h : Shapes c) :
    ∃ (ts : List Ticket) (f : Shapes a), live f ∧ Aligneds (logTrace hn z a) ts ∧
      trace ts = (logTrace hn z a).lists ∧ SizedTickets n ts ∧
      Certified z n ts (together e (fun _ => rootX u.y u.z) g h) (together e f g h) := by
  obtain ⟨ts,f,v,p,r,q⟩ := one_run hn top route hs (split e) (remain g h)
  rw [split_eq,split_eq] at q
  exact ⟨ts,f,v,p,r,q⟩

end

theorem live_path (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (z : Adaptive) :
    ∃ v : ClockPlan.Realization (Adaptive.traces hn d z), Timed z v.built.path := by
  have ge : 257 ≤ n := by omega
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size ge).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have h := SingleRun.partition (by omega : 8 ≤ n) nd
  let e : Division (2*d) (SingleRun.first n d) (SingleRun.second n d) (SingleRun.last n d) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by rw [← Nat.add_assoc,h.total]))
  obtain ⟨u,top,route⟩ := land ge z
  have root := u.right
  rw [top] at root
  obtain ⟨ts,f,vf,af,tf,sf,p⟩ := run_first e ge top route h.pos
    (fun _ => rootX u.y u.z) (fun _ => rootX u.y u.z)
  obtain ⟨us,g,vg,ag,tg,sg,q⟩ := run_first (rotate e) ge top route (h.pos.trans_le h.next)
    (fun _ => rootX u.y u.z) f
  obtain ⟨vs,k,vk,ak,tk,sk,r⟩ := run_first (rotate (rotate e)) ge top route
    ((show 0 < d by omega).trans_le h.rest) f g
  rw [identical] at p
  rw [rotate_eq,rotate_eq] at q
  simp only [rotate_eq] at r
  obtain ⟨p,ph⟩ := p
  obtain ⟨q,qh⟩ := q
  obtain ⟨r,rh⟩ := r
  have matches' : RunLoans.Tickets (Adaptive.traces hn d z) ts us vs := ⟨af,ag,ak⟩
  refine ⟨⟨u.y,u.z,root,ts,us,vs,together e f g k,matches',(sf.append sg).append sk,
    hn,z.hm n,hd,hu,(p.append q).append r,matches'.trace,?_,alive e vf vg vk⟩,
    (ph.append qh).append rh⟩
  intro i
  change u.y+1+(u.z+1)-1 ≤ 2^n
  omega

theorem timing {L : ℕ} {hn : 513 ≤ n} (b : Packed L (Adaptive.traces hn d z) plain) :
    ∃ b' : Packed L (Adaptive.traces hn d z) plain, Timed z b'.path.built.path := by
  obtain ⟨p,h⟩ := live_path hn b.path.built.hd b.path.built.hu z
  exact ⟨⟨p,b.enough,b.paid,b.special⟩,h⟩

end
end ThinMatmul.LiveCap
