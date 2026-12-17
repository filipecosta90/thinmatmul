import ThinMatmul.MultiTurn
import ThinMatmul.MultiPlan

/-! Iterating every move in the dyadic schedule. The initial lengths
are computed backwards from the final three unit lengths. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.Population ThinMatmul.Dyadic
universe u
variable {K : Type u} {n k x y z lo hi : Nat} {steps : List Pair}

def jobs (r : Nat) (l : List Pair) := (turns r l).flatMap Turn.jobs

theorem follow (pts : Available K n k) (d : Dots) (r : Nat) (h : Path steps lo hi) (cap : hi ≤ 2^n)
    (hx : x+1 = lo) (hy : y+z+1 = lo) :
    ∃ X Y Z, X+1 = hi ∧ Y+Z+1 = hi ∧
      Paired K r n k (8*steps.length) d (d.doAll (jobs r steps) n k) (pool (initial r) X Y Z)
        (pool (finalPop r steps) x y z) := by
  induction h generalizing x y z with
  | nil => exact ⟨x,y,z,hx,hy,Carries.refl _ _⟩
  | @cons p l M ok tail ih =>
    let a := choose (finalPop r l) p
    have hp : a.step = p := rfl
    have eq : giveY a + giveZ a = p.h := by
      unfold giveY giveZ
      rw [hp]
      split <;> omega
    have t := (Pair.moves ok).1
    obtain ⟨X,Y,Z,hx',hy',prev⟩ := ih (x := x+p.h) (y := y+giveY a) (z := z+giveZ a)
      cap (by omega) (by omega)
    refine ⟨X,Y,Z,hx',hy',?_⟩
    rw [show jobs r (p::l) = a.jobs ++ jobs r l from rfl, Dots.doAll_append]
    have hcap : a.step.before ≤ 2^n := by
      have := tail.total_shift
      rw [hp]
      omega
    have hs : a.v.total = r := by
      change (finalPop r l).total = r
      rw [(generated r tail).1.total]
      simp [initial,Pop.total,Pop.outside]
    have q := perform_turn (a := a) pts ok hcap (d.doAll (jobs r l) n k) hx hy
    rw [hs] at q
    rw [List.length_cons,Nat.mul_succ]
    exact prev.trans q

def Positive (p : Shape) := 0 < p.x ∧ 0 < p.y ∧ 0 < p.z

theorem pool_positive (v : Pop) (x y z : Nat) : ∀ p ∈ both (pool v x y z), Positive p := by
  intro p h
  simp only [both,mirror,pool,List.map_append,List.map_replicate,List.mem_append,
    List.mem_replicate] at h
  rcases h with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;>
    simp [rootX,rootY,rootZ,Positive,Shape.reflect]

theorem start_need (r x y z : Nat) :
    ∀ p ∈ both (pool (initial r) x y z), p.need = y+z+1 := by
  intro p h
  simp [pool,initial,both,mirror,List.mem_replicate] at h
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [Shape.need,Shape.reflect,rootX] <;> omega

theorem start_size (r x y z : Nat) :
    (both (pool (initial r) x y z)).length = 2*r := by
  simp [both,pool,mirror,initial]
  omega

theorem Available.start (pts : Available K n k) :
    ∃ q : Fin (2^n) → K, Function.Injective q := by
  obtain ⟨q,hq⟩ := pts
  have u : 0 < 2^(n+k) := Nat.pow_pos (by decide)
  let e := show 2^n ≤ 2^n + 2^(n+k) - 1 by omega
  exact ⟨q ∘ Fin.castLE e,fun _ _ h => Fin.ext (congrArg (@Fin.val (2^n + 2^(n+k) - 1)) (hq h))⟩

def dimensions (d : Dots) (r n k b : Nat) :=
  d.doAll (jobs r (Dyadic.schedule b n)) n k

def products (d : Dots) (r n : Nat) :=
  d.copies * d.side * d.width * d.side * (2^n)^(2*r)

/-- The independent formula with all floors, before reserving copies.
The chosen width can be cropped. The same initial field supplies the
points of the root interpolations and of every subsequent batch. -/
theorem build_plan [Field K] (pts : Available K n k) (d : Dots) (r b : Nat)
    {I U V : Nat} (hc : I ≤ (dimensions d r n k b).copies)
    (hs : U ≤ (dimensions d r n k b).side) (hw : V ≤ (dimensions d r n k b).width) :
    ∃ p : Plan K I U V, p.cost = products d r n ∧ p.count = 2*r := by
  obtain ⟨X,Y,Z,_,hy,h⟩ := follow pts d r (path b n) (Nat.le_refl _) (x := 0) (y := 0) (z := 0) rfl rfl
  let l := both (pool (initial r) X Y Z)
  have eq : List.ofFn l.get = l := list_of_get l rfl
  obtain ⟨g,eg,run,_,_⟩ := h [] l.get (by rw [eq,List.append_nil])
  rw [List.append_nil] at eg
  have pos (i : Fin l.length) : Positive (g i) := by
    apply pool_positive _ 0 0 0 _ (eg.mem_iff.mp _)
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨q,hq⟩ := pts.start
  have sz (i : Fin l.length) : (l.get i).need ≤ 2^n :=
    Nat.le_of_eq ((start_need r X Y Z _ (List.get_mem l i)).trans hy)
  let p : Plan K I U V := ⟨l.length,d.dims.atFactors l.get,(dimensions d r n k b).dims.atFactors g,
    fun _ => 2^n,sz,fun _ => q,fun _ => hq,run,hc,hs,hs,hw,pos⟩
  refine ⟨p,?_,start_size ..⟩
  change History.cost (d.dims.atFactors l.get) (fun _ => 2^n) = _
  unfold History.cost
  rw [← list_of_range,List.map_const',List.length_finRange,List.prod_replicate_nat]
  change d.copies * d.side * d.width * d.side * (2^n)^l.length = _
  rw [show l.length = 2*r from start_size ..]
  rfl

end ThinMatmul.MultiState
