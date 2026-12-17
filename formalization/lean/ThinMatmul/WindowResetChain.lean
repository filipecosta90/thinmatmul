import ThinMatmul.WindowResetPolicy

/-!
# Composing window readers

At every change of partition the next reader needs a supported input.
The condition below tests the prefixes of the intended summed maps.
It imposes no condition on intermediate padded coordinates.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind Std BlockVariance BlockVariance.Reader WindowPower WindowShear SpareCopies
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r : Nat} {S : Type}
    {g : S → A}

namespace WindowData
def one (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] {l : List (Reader K N)} (s : Setup l) :
    WindowData K N l.length (globalGrade A l) where
  X := Unit
  ref := ()
  classes := ⟨[()],by intro x; cases x; simp⟩
  distinct := by simp
  readers := fun _ => l
  count := fun _ => rfl
  part := ⟨fun _ z => z,fun z => ⟨(),z⟩,by intro x z; cases x; rfl,fun _ => rfl⟩
  setup := fun _ => s
  common := fun _ => rfl
  offset := fun _ => 0
  fixed := by intro x z; rw [AddCommMonoid.add_zero]; rfl

def accepts (W : WindowData K N r g) (v : Vec K S) : Prop :=
  ∀ x z, v (W.part.put x z) ≠ 0 → ∃ w,
    (W.setup x).Valid (coordLabels (roots (W.readers x)) z) w

def legal : List (WindowData K N r g) → Vec K S → Prop
  | [], _ => True
  | W::ws, v => W.accepts v ∧ legal ws (W.summed v)

def totalMap : List (WindowData K N r g) → Op K S
  | [] => id
  | W::ws => totalMap ws ∘ W.summed

theorem compose (ws : List (WindowData K N r g)) (v : Vec K S) (h : legal ws v) :
    Reset.original (ws.map reset) v = totalMap ws v := by
  induction ws generalizing v with
  | nil => rfl
  | cons W ws ih =>
    rw [List.map_cons,Reset.original,totalMap,Function.comp_apply,Function.comp_apply,
      W.supported v h.1]
    exact ih _ h.2
end WindowData

namespace DyadicBlock.Budget
variable {d b k : Nat} {w : Budget K N d b k}
structure Policies (w : Budget K N d b k) (A : Type v) [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] where
  windows : List (WindowData K N w.readers.length (globalGrade A w.readers))
  count : windows.length = (parts k w.bands).length
  total : (windows.map fun W => (moves (W.readers W.ref)).length).sum = (moves w.readers).length

def Policies.toBlock (p : w.Policies A) : w.Block A where
  windows := p.windows.map WindowData.reset
  count := by rw [List.length_map,p.count]
  total := by simp only [List.map_map,Function.comp_def,WindowData.actions]; exact p.total

end DyadicBlock.Budget
end ThinMatmul.ReaderPolicy
