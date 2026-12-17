import RouteFamily

namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

variable {A D : Dots} {F G : Shapes s} {jobs : List Job} {bs : List (List Job)}
    {H : ℕ}

theorem relabel (p : Relabel A D) (I : ℕ) {π : Fin s → Fin s}
    (perm : Interpolate.Reorders π) (eq : F = G ∘ π) :
    Routing (p.restrict (K hm) I perm eq) := by
  have inj (i k : Fin 3) : Function.Injective (p.wire i k (I:=I) π) := by
    intro x y h
    simp only [Relabel.wire,Prod.mk.injEq,Relabel.send_same] at h
    refine Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 ?_))
    funext k
    obtain ⟨i,rfl⟩ := PackedBranch.onto perm k
    exact congrFun h.2.2.2 i
  simp only [Routing,Relabel.restrict,MultiTensor.route]
  exact ⟨⟨p.wire 2 1 π,(fun _ => p.wire_mem _ _ eq MultiState.Shape.x),
      fun _ _ _ _ e => inj 2 1 e,fun _ _ => same_delta _ _⟩,
    ⟨p.wire 0 2 π,(fun _ => p.wire_mem _ _ eq MultiState.Shape.y),
      fun _ _ _ _ e => inj 0 2 e,fun _ _ => same_delta _ _⟩,
    ⟨p.wire 1 0 π,(fun _ => p.wire_mem _ _ eq MultiState.Shape.z),
      fun _ _ _ _ e => inj 1 0 e,fun _ _ => same_delta _ _⟩⟩

theorem step (f : Frame (K hm) j D) (I : ℕ) (a : PackedBranch.Layout s j)
    (small : ∀ i, Fits P B f.method (f.widths i)) :
    Oriented P B (f.step I a) := by
  have r : Routing (f.openAt.route (K hm) I a.start) :=
    relabel f.openAt I (π:=id) (by simp [Interpolate.Reorders]) rfl
  have g := core f I a small
  have nd := MultiState.Config.distinct (K:=K hm) (config I f.entry a.start)
  exact ⟨g.1.prepend r.1 nd.1,g.2.1.prepend r.2.1 nd.2.1,g.2.2.prepend r.2.2 nd.2.2⟩

theorem sort (f : Frame (K hm) j D) (I : ℕ) (a : PackedBranch.Layout s j)
    (small : ∀ i, Fits P B f.method (f.widths i)) :
    Oriented P B (f.sorted I a) := by
  have r (h : Rank j.batch) : Routing (sortBranch a (K hm) I (f.leave a h) h) := by
    unfold sortBranch
    exact Routing.roots ..
  have g := step f I a small
  have nd (h : Rank j.batch) := MultiState.Config.distinct (K:=K hm)
    (config I (f.leave a h) (a.next h))
  exact ⟨g.1.post (fun h => (r h).1) (fun h => (nd h).1),
    g.2.1.post (fun h => (r h).2.1) (fun h => (nd h).2.1),
    g.2.2.post (fun h => (r h).2.2) (fun h => (nd h).2.2)⟩

def Ready (n : ℕ) : {l : List Job} → {F G : Shapes s} → {p : Plan s l F G} →
    {V : Dots} → Flow (K hm) s D p V → Prop
  | _,_,_,_,_,.done _ => True
  | _,_,_,_,_,.fork f g => (∀ i, f.widths i ≤ n^94 ∧ Heights (n^29) f.method (f.widths i))
      ∧ ∀ h, Ready n (g h)
  | _,_,_,_,_,.sort f g => (∀ i, f.widths i ≤ n^94 ∧ Heights (n^29) f.method (f.widths i))
      ∧ ∀ h, Ready n (g h)

def Bounded (n : ℕ) (pick : Flow.Selector (K hm)) :=
  ∀ {s H : ℕ} {V : Dots} {F G : Shapes s} {l : List Job} {x : Pools}
    (p : Plan s l F G) (pos : 0 < H) (ok : Pooled l H V x)
    (f : Flow (K hm) s (returned l H V) p V), pick p pos ok = some f → Ready n f

def Room (n P : ℕ) (j : Job) := (j.b+j.r+j.a)*((j.p+1)*(j.p+1)*n^94) ≤ P

theorem loc {z : Method (K hm) j} {w : ℕ} (room : Room n P j)
    (ok : w ≤ n^94 ∧ Heights (n^29) z w) : Fits P (n^29) z w := by
  have u := ReaderSwap.apart (second:=z.second) z.pos
  refine ⟨ok.2,le_trans ?_ room⟩
  apply Nat.mul_le_mul_left
  rw [capacity,z.count]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by rw [← z.count]; omega)) ok.1

theorem compiled {p : Plan s jobs F G} (f : Flow (K hm) s D p A) (I : ℕ)
    (room : ∀ j ∈ jobs, Room n P j) (ok : Ready n f) :
    Compiled P (n^29) (f.compile I) := by
  induction f with
  | done ret =>
    rw [Flow.compile]
    exact Compiled.leaf (relabel ..)
  | fork f g ih =>
    rw [Flow.compile]
    rw [Ready] at ok
    exact Compiled.branch (step f I _ (fun i => loc (room _ List.mem_cons_self) (ok.1 i)))
      (fun h => ih h (fun _ e => room _ (List.mem_cons_of_mem _ e)) (ok.2 h))
      (fun _ => MultiState.Config.distinct _)
  | sort f g ih =>
    rw [Flow.compile]
    rw [Ready] at ok
    exact Compiled.branch (sort f I _ (fun i => loc (room _ List.mem_cons_self) (ok.1 i)))
      (fun h => ih h (fun _ e => room _ (List.mem_cons_of_mem _ e)) (ok.2 h))
      (fun _ => MultiState.Config.distinct _)

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
