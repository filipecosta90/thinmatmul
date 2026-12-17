import StraightAlgebraPaths

/-! The ordered expansion used by the batch decoder. Compiling these
rows by integer products gives exactly the algebra coordinates the
generated linear network reads. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.BudgetTransfer.AlgebraDots
open IntegralAlgebra SmoothOrders GradedExpansion WindowPower Layer StoppedList
variable {m b P t r I x y k n : ℕ} {S J : Type}
    (a : Unpadded.Layout J S) (fs : List (Step (E m) S P))
    (bs : List (Band S ℚ)) (ports : Ports J S (E m) I x y k r t) (n : ℕ) (γ : ℚ)

local notation "D" => data a fs bs ports n γ

def labels : List (List (E m)) :=
  (List.finRange r).flatMap fun w =>
    (walk (base fs) (WindowPower.stop bs t γ n) fs.length (ports.slot w)).map
      fun z => (D).active z.depth z.slot :: z.labels

theorem read_labels :
    (labels a fs bs ports n γ).map value = ((D).wires fs.length).map
      (fun z => (D).active z.2.depth z.2.slot * z.2.coeff) := by
  rw [labels,Data.wires,List.map_flatMap,List.map_flatMap]
  congr 1
  funext w
  change _ = List.map _ (List.map (w,·)
    ((plan (base fs) t (WindowPower.stop bs t γ n)).expand fs.length (ports.slot w)))
  rw [← walk_eq,List.map_map,List.map_map,List.map_map]
  rfl

theorem label_count :
    (labels a fs bs ports n γ).length = ((D).wires fs.length).length := by
  simpa only [List.length_map] using congrArg List.length (read_labels a fs bs ports n γ)

def read (j : Fin ((D).wires fs.length).length) :=
  (labels a fs bs ports n γ).get (j.cast (label_count a fs bs ports n γ).symm)

theorem read_eq (j : Fin ((D).wires fs.length).length) :
    value (read a fs bs ports n γ j) = (D).scalar fs.length j := by
  have e := congrArg (fun l => l[j.val]?) (read_labels a fs bs ports n γ)
  simp only [List.getElem?_map,List.getElem?_eq_getElem j.isLt,
    List.getElem?_eq_getElem (j.isLt.trans_eq (label_count a fs bs ports n γ).symm),
    Option.map_some,Option.some.injEq] at e
  exact e

theorem coordinate_eq (j : Fin ((D).wires fs.length).length) :
    compile (tower m).D (read a fs bs ports n γ j) =
      coordinates (tower m).D ((D).scalar fs.length j) := by rw [compile_eq,read_eq]

theorem read_small (small : ∀ f ∈ fs, EdgeBits m b f)
    (j : Fin ((D).wires fs.length).length) :
    let l := read a fs bs ports n γ j
    l.length ≤ fs.length*t+1 ∧ ∀ x ∈ l, Height (orders m) x (2^b) := by
  intro l
  have h : l ∈ labels a fs bs ports n γ := List.get_mem _ _
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp h
  obtain ⟨z,hz,e⟩ := List.mem_map.mp hw
  obtain ⟨len,g⟩ := walk_small _ fs small _ _ z hz
  rw [←e]
  refine ⟨Nat.succ_le_succ len,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hit
  · rw [Data.active]
    split
    · exact zero_bits m b
    · exact one_bits m b
  exact g u hit

end ThinMatmul.BudgetTransfer.AlgebraDots
