import GradeWindowFrame

/-! Compute the eight scores for a window from the labels of its row.
The two parity classes share a single scan of the row coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open GradedMoments Layer WindowPower WindowShear RationalStop BlockVariance.Reader
variable {F : Type} [Lean.Grind.CommRing F] {n h : ℕ} {S : Type}
open SpareCopies ReaderPolicy ChainRows.Prefix.Machine.Space
variable {r τ m : ℕ} {g : S → ℚ}

def letters (h : ℕ) : (r : ℕ) → addresses (h+1) r → List ℕ
  | 0, _ => []
  | r+1, t => t.1.val :: letters h r t.2

theorem letters_len (j : addresses (h+1) r) : (letters h r j).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg Nat.succ (ih j.2)

theorem letters_small (j : addresses (h+1) r) (x : ℕ) (v : x ∈ letters h r j) : x ≤ h := by
  induction r with
  | zero => simp [letters] at v
  | succ r ih =>
    rcases List.mem_cons.mp v with e|p
    · exact e ▸ Nat.le_of_lt_succ j.1.isLt
    · exact ih j.2 p

theorem letters_eq (l : List (SpareCopies.Factor F)) (e : SpareCopies.digits l = r)
    (j : addresses (h+1) r) (x : coords l) :
    address h l (position (h+1) l (cast (congrArg (addresses (h+1)) e.symm) j) x) =
      letters h r j := by
  subst r
  simp only [cast_eq]
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons j.1.val) (ih x.2 j.2)

theorem fromRow (w : WindowData (E m) n r g) (z : Carrier (h+1) r S) :
    labels (packFrame h w) z = letters h r z.1 :=
  letters_eq _ (w.reset.axes_count (w.part.get z.2).1) z.1 (w.part.get z.2).2

theorem windowList (hn : 2 ≤ n) (ws : List (WindowData (E m) n r g))
    (z : Carrier (h+1) r S) :
    ((RationalStop.timing hn (ws.map (packFrame h))).bs.map (fun b => b.grade z)) =
      (List.replicate ws.length ((bank h false (letters h r z.1)).map Fraction.read)).flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,RationalStop.timing,Timing.join,List.map_append,List.map_map,
      List.length_cons,List.replicate_succ,List.flatten_cons,atFrame,fromRow]
    exact congrArg (List.append _) ih

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
