import SeedInput

/-! Each finite shelf executes the corresponding level of the proof on
every retained trial, even if the panel and shape checks fail. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n i j N L C t d q u v h w a b : ℕ} {ρ σ A : ℝ}

theorem use_valid (p : Shelf n N C L) (cert : p.val.Valid C L σ)
    (f : Reader n L σ (catalogCost L C))
    (same : ∀ q hq ok, f q hq = p.val.build cert q hq ok)
    (t t' : Runtime d) (a b : ℕ) (xs : List Entry)
    (size : 2^(n*q) ≤ 8*N) (tail : t h w xs = t' h w xs) :
    usePages p t a b ((q,u,v,h,w)::xs) =
      extend f t' a b ((q,u,v,h,w)::xs) := by
  have ok : n*q ≤ (8*N).log2 := by
    have m := cheap_iff.mpr size
    simp only [cheap,decide_eq_true_eq] at m
    exact m.2
  simp only [usePages,extend,ok,↓reduceDIte,tail]
  by_cases hq : Φ n ≤ q
  · simp only [hq,↓reduceDIte,same q hq ok]
    exact onRow_eq _ (p.val.fetch cert q hq ok).property _ cert.large cert.time
      cert.reserve cert.lo cert.hi (parameters cert.large hq) a b u v (fun _ => t' h w xs)
  · simp only [hq,↓reduceDIte]

def Plays (N : ℕ) (s : Shelf n N C L) (f : Reader n L ρ A) : Prop :=
  ∀ {d q u v h w a b} (t : Runtime d) (z : Book L ρ A d) (xs : List Entry),
    2^(n*q) ≤ 8*N → t h w xs = z.run h w xs →
    usePages s t a b ((q,u,v,h,w)::xs) = (Book.more n f z).run a b ((q,u,v,h,w)::xs)

theorem near (g : Flat.Input n t L N) (ht : 2 ≤ t)
    (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ)) :
    ∃ s ∈ g.strips, ∃ f : Reader n L ρ (catalogCost L (Flat.scaleCost L)+2), Plays N s f := by
  obtain ⟨j,hj,e⟩ := g.close ht lo hi
  obtain ⟨f,same⟩ := g.extend j
  have p := g.label j
  have pos : 0 < n := Nat.lt_of_lt_of_le (by decide) p.large
  have lower : 0 ≤ ρ := (by positivity : 0 ≤ 1/(t:ℝ)).trans lo
  have upper : ρ ≤ 1 := hi.trans (sub_le_self _ (by positivity))
  refine ⟨g.shelf j,hj,fun q h => Grid.shift (f q h) pos e lower upper p.lo p.hi,?_⟩
  intro d q u v h w a b r z xs size tail
  rw [← extend_eq f pos p.lo p.hi z e lower upper]
  exact use_valid (g.shelf j) p f same r z.run a b xs size tail

theorem match_trials {p : Shelf n N C L} {p' : Shelf i N C L} {p'' : Shelf j N C L}
    {f : Reader n L ρ A} {g : Reader i L ρ A} {v : Reader j L ρ A}
    (one : Plays N p f) (two : Plays N p' g) (three : Plays N p'' v) (a b : ℕ)
    (xs : List Entry) (hit : xs ∈ trials [n,i,j] N) :
    pagedTriple (p,p',p'') a b xs = (layers n i j f g v).run a b xs := by
  obtain ⟨q,k,r,h,w,ys,rfl,s,_,_,_,_,hy,by'⟩ :=
    unroll hit (N:=8*N) (by simp)
  obtain ⟨q',u',v',h',w',zs,rfl,s',_,_,_,_,hz,bz⟩ := unroll hy by'
  obtain ⟨q'',u'',v'',h'',w'',ls,rfl,s'',_⟩ := unroll hz bz
  unfold pagedTriple layers
  apply one _ _ _ s
  apply two _ _ _ s'
  apply three _ _ _ s''
  rw [Book.run]
  rfl

theorem scan_mem (l : List (List Entry)) (fs : List (Runtime 3))
    (a b K W R : ℕ) (f : Runtime 3) (mem : f ∈ fs)
    (hit : ∃ p, search f a b K W R l = some p) :
    ∃ u, scan l a b K W R fs = some u := by
  induction fs with
  | nil => simp at mem
  | cons t ts ih =>
    rw [scan]
    rcases List.mem_cons.mp mem with rfl|h
    · obtain ⟨p,e⟩ := hit
      rw [e]
      exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · exact ih h

end ThinMatmul.Cascade.Compile.Guarded
