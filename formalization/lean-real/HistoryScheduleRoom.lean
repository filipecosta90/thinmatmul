import HistoryScheduleProbe
/-!
The addresses passed along by `RunsParallel.append` admit a composable
one-lookup implementation. The charge for the preceding address appears
exactly once. The raw rank scan, the two physical lists and all pair
constructors are included. The prices for the original history getter
and equality of the non-history coordinate are external parameters.
-/
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost
open IntegralAlgebra.VectorBranch (On Selected)
open PackedHistory (History Batch)
open SingleRun (ranks)
open LiveCap.Computed.Unrank
variable {A X Y S : Type} {xs : List X} {ys : List Y} {l : List Batch} {d : ℕ}

def columns (x : History l) (ys : List Y) : Schedule (Source x ys) :=
  sigmaSchedule (choices x) (fun _ => keys ys)

theorem columns_nd (x : History l) (h : ys.Nodup) :
    (columns x ys).entries.Nodup :=
  sigma_nd _ _ (choices_nd x) (fun _ => h.attach)

theorem fits (x : History l) (ok : Room l xs ys) (h : ys.Nodup) :
    (columns x ys).size ≤ xs.length := by
  obtain ⟨i⟩ := ok x
  have sub : (columns x ys).entries.map i ⊆ xs.attach := fun {_} _ => List.mem_attach ..
  have e := (((columns_nd x h).map i.injective).subperm sub).length_le
  rw [List.length_map,List.length_attach] at e
  exact e

def locate [DecidableEq Y] {x : History l} (xs : List X)
    (z : Source x ys) (fee : ℕ) : Invoice (Option (On xs)) :=
  let t := table x
  let w := ys.attach
  let source := t.value.flatMap (fun i => w.map (Sigma.mk i))
  let target := xs.attach
  let run := probe (compare fee) z source target
  ⟨run.value,tariff t + 10*(t.value.length + w.length + source.length + target.length + 1) +
    run.bits⟩

theorem locate_eq [DecidableEq X] [DecidableEq Y] {x : History l}
    (ok : Room l xs ys) (hx : xs.Nodup) (hy : ys.Nodup) (z : Source x ys) (fee : ℕ) :
    (locate xs z fee).value = some (serial (columns x ys) (keys xs) (ok _) z) := by
  simp only [locate,table_eq]
  exact probe_serial (compare fee) (compare_ok _) z (columns x ys) (keys xs)
    (columns_nd _ hy) hx.attach (ok _)

def rowPrice (h copies nx ny eqfee : ℕ) :=
  44*h*copies*(2*h+1)^2 + 10*(copies+ny+nx+nx+1) +
    (2 + nx*((8*h+2)*(2*h+1)^2 + eqfee+8+8))

theorem locate_cost [DecidableEq Y] {x : History l} (ok : Room l xs ys)
    (hy : ys.Nodup) (z : Source x ys) (fee : ℕ) :
    (locate xs z fee).bits ≤ rowPrice (height l) (ranks l) xs.length ys.length fee := by
  have eq : ∀ i j : Source x ys, (compare fee i j).bits ≤
      (8*height l+2)*(2*height l+1)^2 + fee+8 := by
    intro i j
    have c : l.length ≤ height l := by unfold height; omega
    exact Nat.add_le_add_right (Nat.add_le_add_right ((compare_price i.1.val j.1.val).trans
      (Nat.mul_le_mul_right _ (by omega))) _) _
  have c : ((table x).value.flatMap (fun i => ys.attach.map (Sigma.mk i))).length ≤ xs.length := by
    rw [table_eq]
    exact fits _ ok hy
  have a : (table x).value.length ≤ ranks l := by rw [table_eq]; exact choices_size _
  simp only [locate,rowPrice,List.length_attach]
  refine Nat.add_le_add (Nat.add_le_add (table_price _) (Nat.mul_le_mul_left _ ?_))
    ((probe_cost _ eq _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _))
  omega

/-- Composable code with its per-read price. -/
structure Getter (f : A → S) (q : ℕ) where
  get : A → Invoice S
  correct : ∀ a, (get a).value = f a
  bound : ∀ a, (get a).bits ≤ q

variable [DecidableEq X] [DecidableEq Y] {p : A → History l}
  {src : Cells d A xs ↪ S} {q k : ℕ}

def extend (ok : Room l xs ys) (hx : xs.Nodup) (hy : ys.Nodup)
    (prev : Getter src q) (fee : ℕ) (read : Getter p k) :
    Getter (liftRooms ok p src) (q+k+rowPrice (height l) (ranks l) xs.length ys.length fee+16) := by
  let pair := fun z : Cells d (More p) ys =>
    let v := read.get z.2.1.1
    let s : Selected 0 v.value :=
      ⟨z.2.1.2.val,by rw [show v.value = p z.2.1.1 from read.correct _]; exact z.2.1.2.property⟩
    (⟨s,z.2.2⟩ : Source v.value ys)
  let loc := fun z => locate xs (pair z) fee
  have eq (z) : (loc z).value = some
      (serial (columns (p z.2.1.1) ys) (keys xs) (ok _)
        (⟨z.2.1.2,z.2.2⟩ : Source (p z.2.1.1) ys)) := by
    have move : ∀ {x y : History l} (_e : x = y) (t : Source y ys),
        (locate xs (x:=x) (⟨⟨t.1.val,by rw [_e];exact t.1.property⟩,t.2⟩ : Source x ys) fee).value =
        some (serial (columns y ys) (keys xs) (ok _) t) := by
      intro x y e t
      cases e
      exact locate_eq ok hx hy _ fee
    exact move (read.correct _) (⟨z.2.1.2,z.2.2⟩ : Source (p z.2.1.1) ys)
  let parent := fun z => prev.get
    (z.1,z.2.1.1,(loc z).value.get (by rw [eq];rfl))
  refine ⟨fun z => ⟨(parent z).value,(parent z).bits + (read.get z.2.1.1).bits +
      (loc z).bits + 16⟩,?_,?_⟩
  · intro z
    dsimp only [parent]
    rw [prev.correct]
    simp only [eq,Option.get_some]
    rfl
  · intro z
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (prev.bound _) (read.bound _))
      (locate_cost ok hy (pair z) fee)) _

open Cascade.Compile Poly in
theorem rowPrice_poly {h copies nx ny fee : ℕ → ℕ} (a : Poly h)
    (b : Poly copies) (c : Poly nx) (d : Poly ny) (e : Poly fee) :
    Poly (fun N => rowPrice (h N) (copies N) (nx N) (ny N) (fee N)) := by
  have s := (((constant 2).mul a).add (constant 1)).power 2
  have t := (((((constant 8).mul a).add (constant 2)).mul s).add e).add (constant 8)
  exact (((((constant 44).mul a).mul b).mul s).add
    ((constant 10).mul ((((b.add d).add c).add c).add (constant 1)))).add
    ((constant 2).add (c.mul (t.add (constant 8))))

end ThinMatmul.ChainRows.Prefix.HistoryCost
