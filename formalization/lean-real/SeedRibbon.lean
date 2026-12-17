import SeedBody
import ChainEnd

/-! Executable sparse descriptions for a single chained leg. The
list of tests stays rational through both endpoint insertions. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
namespace ThinMatmul.ChainRows
open IntegralAlgebra IntegralLayers WindowPower
variable {n d C Q B m H I J a b : ℕ} {S X : Type} {hm : 0 < m}
  {s : Schedule S} {matrix : Bool} {w u : Limit}

structure Ribbon (hm : 0 < m) (S : Type) (Q : ℕ) where
  fs : StepList hm S Q
  bs : List (Band S ℚ)

namespace Ribbon

structure Rated (t : Ribbon hm S Q) (n d C B : ℕ) (s : Schedule S) (matrix : Bool)
    (w : Limit) : Prop where
  depth : t.fs.length ≤ w.steps
  power : exponent t.fs ≤ w.power
  bits : ∀ f ∈ cleared t.fs, EdgeBits m B f
  grade : matrix = true → ∃ g : Graded hm n d C Q s,
    g.fs = t.fs ∧ g.bs = t.bs.map RationalStop.real ∧ budget g.bs ≤ w.grade

def seq (f g : Ribbon hm S Q) : Ribbon hm S Q :=
  ⟨g.fs ++ f.fs, g.bs ++ f.bs.map (shift g.fs.length)⟩

theorem Rated.seq {f g : Ribbon hm S Q} (x : f.Rated n d C B s matrix w)
    (y : g.Rated n d C B s matrix u) : (f.seq g).Rated n d C B s matrix (w+u) where
  depth := by
    rw [Ribbon.seq,List.length_append,Nat.add_comm]
    exact Nat.add_le_add x.depth y.depth
  power := by
    change exponent (g.fs ++ f.fs) ≤ _
    rw [show exponent (g.fs ++ f.fs) = exponent g.fs + exponent f.fs by simp [exponent],Nat.add_comm]
    exact Nat.add_le_add x.power y.power
  bits := by
    intro a ha
    change a ∈ cleared (g.fs ++ f.fs) at ha
    rw [show cleared (g.fs ++ f.fs) = cleared g.fs ++ cleared f.fs from List.map_append] at ha
    exact (List.mem_append.mp ha).elim (y.bits _) (x.bits _)
  grade := by
    intro yes
    obtain ⟨a,ha,hga,sa⟩ := x.grade yes
    obtain ⟨b,hb,hgb,sb⟩ := y.grade yes
    refine ⟨b.append a,congrArg₂ List.append hb ha,?_,?_⟩
    · change b.bs ++ a.bs.map (shift (raw b.fs).length) = _
      simp only [hgb,hga,hb,Ribbon.seq,List.map_append,List.map_map,raw,List.length_map]
      rfl
    · rw [Graded.cost,Nat.add_comm]; exact Nat.add_le_add sa sb

def wire (hm : 0 < m) (Q : ℕ) (f : S → Option S) : Ribbon hm S Q :=
  ⟨[Graded.wireFactor hm Q f],[⟨0,1,1,by decide,fun _ => 0,fun _ => true⟩]⟩

theorem wire_rated (f : S → Option S) :
    (wire hm Q f).Rated n d C B s matrix wiring := by
  refine ⟨le_rfl,le_rfl,Graded.wire_small (n:=n) (d:=d) (C:=C) (s:=s) f,?_⟩
  intro _
  exact ⟨Graded.wire hm n d C Q s f,rfl,by
    simp [Graded.wire,wire,RationalStop.real],le_rfl⟩

open GroupedRect.Combine (blocks blocks_nd)
open StoppedList (Input)
open PackedFourier (apart)
open MultiTensor (delta)

def find [DecidableEq S] (xs : Schedule X) (q : X ↪ S) (z : S) : Option X :=
  xs.entries.find? (fun i => decide (q i = z))

theorem find_eq [DecidableEq S] (xs : Schedule X) (q : X ↪ S) (z : S) :
    find xs q z = locate q z := by
  unfold find
  cases h : xs.entries.find? (fun i => decide (q i = z)) with
  | none =>
    cases e : locate q z with
    | none => rfl
    | some i =>
      have h' := List.find?_eq_none.mp h i (xs.covers i)
      simp [locate_some _ _ _ e] at h'
  | some i =>
    have e : q i = z := of_decide_eq_true (show decide (q i = z) = true from List.find?_some (p:=fun x => decide (q x = z)) h)
    rw [← e,locate_at]

variable {xs : List X}
def bind [DecidableEq S] (le : I ≤ H*J)
    (p : Ports H xs S) (q : Ports H (blocks J a b).entries S)
    (src : Input I a b ↪ S) (u : Request H xs S) (t : Ribbon hm S Q) : Ribbon hm S Q :=
  let first := fun z => (find (blocks I a b) (entry le q) z).map src
  let last := fun z => (u z).map p
  (wire hm Q last).seq (t.seq (wire hm Q first))

theorem Rated.bind [DecidableEq S] (le : I ≤ H*J)
    (p : Ports H xs S) (q : Ports H (blocks J a b).entries S)
    (src : Input I a b ↪ S) (u : Request H xs S) {t : Ribbon hm S Q}
    (r : t.Rated n d C B s matrix w) :
    (t.bind le p q src u).Rated n d C B s matrix (finish w) :=
  (wire_rated _).seq (r.seq (wire_rated _))

theorem bind_run [DecidableEq S] (s : Schedule S) (le : I ≤ H*J)
    {p : Ports H xs S} {q : Ports H (blocks J a b).entries S}
    {f : Input J a b → X → K hm}
    {t : Ribbon hm S Q} (h : Acts t.fs p q f)
    (src : Input I a b ↪ S) (u : Request H xs S)
    (i : Input I a b) :
    Layer.run (raw (t.bind le p q src u).fs) (delta (src i)) = fetch le f u i := by
  let first := fun z => (locate (entry le q) z).map src
  let last := fun z => (u z).map p
  let v := Layer.run (raw (wire hm Q first).fs) (delta (src i))
  have hv := h.onCopy blocks_nd v (apart le i).1 (apart le i).2 ((blocks J a b).covers _) (by
    intro j y hy
    exact (Graded.wire_eval (n:=0) (d:=0) (C:=0) (s:=s) first _ _).trans (prepare le q src i j y hy))
  funext z
  unfold bind
  simp only [find_eq]
  change Layer.run (raw (((wire hm Q first).fs ++ t.fs) ++ (wire hm Q last).fs)) _ z = _
  simp only [raw,List.map_append,Layer.run_append]
  change Layer.run (raw (Graded.wire hm 0 0 0 Q s last).fs) (Layer.run (raw t.fs) v) z = _
  rw [Graded.wire_eval]
  unfold fetch last
  cases u z with
  | none => rfl
  | some l => exact hv _ _ l.2.2

end Ribbon
end ThinMatmul.ChainRows
