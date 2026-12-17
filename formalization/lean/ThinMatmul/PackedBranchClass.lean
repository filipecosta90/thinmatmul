import ThinMatmul.PackedBranchZeros

/-!
# Class support on the two moves

The lift and the decoder in the routed tensor restriction have the
polynomial lengths required by the dyadic steps. Expose their actions
after transporting across those length equalities.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
universe u
variable {K : Type u} [CommRing K] {h n L a b c : Nat}

private theorem sized_put (K : Type u) [CommRing K] (hn : 0 < n) (hh : 0 < h)
    (e : L = a1 false n*h) :
    (show Lift K (n+1) (p false n) h (n*h) L from by
       rw [e]; exact directionLift K false hn hh).put = send false hh := by
  subst L
  rfl

private theorem sized_get (K : Type u) [CommRing K] (hn : 0 < n) (hh : 0 < h)
    (e : L = n*h) :
    (show {D : Decoder K (n+1) (p true n) h L // DLinear D} from by
       rw [e]; exact ⟨directionDecoder K true hn hh,direction_linear K true hn hh⟩).val.get =
    decode hn hh (s:=true) := by
  subst L
  rfl

theorem first_put (K : Type u) [CommRing K] (hn : 0 < n) (hh : 0 < h)
    (size : c+a = a1 false n*h) (x : Address (n+1) (p false n)) :
    (firstMove K hn hh size).put true x = send false hh (onePoly x) :=
  congrFun (sized_put K hn hh size) _

theorem second_get (K : Type u) [CommRing K] (hn : 0 < n) (hh : 0 < h)
    (size : b+a = n*h) (x : Address (n+1) (p true n)) (X : RowsAt K (n+1) (p true n)) :
    (secondMove K hn hh size).get false x X =
    decode hn hh (s:=true) X x.1 x.2.1 x.2.2 := by
  exact congrFun (congrFun (congrFun (congrFun (sized_get K hn hh size) X) x.1) x.2.1) x.2.2

theorem first_class (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (q : Bool) (x : Address (n+1) (p false n)) (k : Fin (n*h+h)) (d : Digit false n)
    (nz : value ((firstMove K hn hh size).put q x)
      ((coordinate hn d).1,(coordinate hn d).2,k) ≠ 0) :
    allowed false d.fst q := by
  obtain ⟨j,i⟩ := d
  cases q <;> cases j
  · exact .inl rfl
  · exact .inr ⟨by simp,rfl⟩
  · rw [first_put] at nz
    exact (nz (send_ordinary hn hh _ i _)).elim
  · exact .inl rfl

theorem second_class (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (q : Bool) (x : Address (n+1) (p true n)) (k : Fin (b+h+a)) (d : Digit true n)
    (nz : classOutput hn (s:=true) (fun t =>
        (secondMove K hn hh size).get q x (unit (t.1,t.2,k))) (coordinate hn d) ≠ 0) :
    allowed true d.fst q := by
  obtain ⟨j,i⟩ := d
  cases q <;> cases j
  · exact .inl rfl
  · apply False.elim
    change Fin n at i
    apply nz
    simp only [classOutput,coordinate]
    rw [transport_at (ReaderSwap.low hn) (pivot (second:=true) hn) (fun _ _ => pivot_inj hn)]
    simp only [second_get,paired_decode]
    grind
  · exact .inr ⟨by simp,rfl⟩
  · exact .inl rfl

end ThinMatmul.PackedBranch.Parallel
