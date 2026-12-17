import RouteRaw
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open ReaderSwap PolynomialSplit BinarySplit
open PackedBranch (Job)
open PackedBranch.Parallel hiding Bound
noncomputable section
variable {m n v w a b c r d B : ℕ} {s : Bool} {hm : 0 < m} {j : Job}

theorem putBound (S : Split (K hm) (n+1) (p s n) a b c r) (q : Bool)
    (lift : Lifts (limit s n) S.lift) (y : Address (n+1) (p s n))
    (i : Cell (n+1) (p s n) (b+r)) :
    Bound (limit s n) (value (S.put q y) i) := by
  cases q with
  | true => exact lift y _ _ _
  | false =>
    have h (j k) : Bound 1 (oneRow (K:=K hm) y i.1 j k) := by
      unfold oneRow
      split
      · exact Bound.one
      exact Bound.zero _
    exact ((h _ _).sub (Bound.shifted (h _) _ _)).weaken (by unfold limit; omega)

theorem getBound (S : Split (K hm) (n+1) (p s n) a b c r) (q : Bool)
    (read : Reads (limit s n) S.decode) (y : Address (n+1) (p s n))
    (i : Cell (n+1) (p s n) (b+r+a)) :
    Bound (limit s n) (S.get q y (PackedBranch.Parallel.unit i)) := by
  cases q with
  | false => exact read i _ _ _
  | true =>
    suffices h : ∀ t (i : Cell (n+1) t (b+r+a)),
        Bound t (PackedBranch.Parallel.read r (b+a) c
          (PackedBranch.Parallel.unit (K:=K hm) i y.1) y.2.2) from
      (h _ i).weaken (by unfold limit; omega)
    intro t i
    cases t with
    | zero => exact Bound.zero _
    | succ t =>
      rw [PackedBranch.Parallel.read,Q,middle]
      split
      · exact Bound.combined (rawUnit i y.1) _ _
      exact Bound.zero _

theorem routed (z : Method (K hm) j) (w : ℕ)
    (put : Lifts (limit z.second z.n) z.split.lift)
    (get : Reads (limit z.second z.n) z.split.decode)
    (hp : price z.second z.n (limit z.second z.n) ≤ 2^B) :
    Heights B z w := by
  intro q
  constructor
  · intro y x
    obtain ⟨k,t⟩ := x
    erw [Split.routed,Split.wired_right z.split z.pos _ _ q y k t]
    apply Bound.weaken _ hp
    apply columnBound
    · exact putBound _ _ put _
    · intro x h
      exact inputClass z.pos h
  · intro y x
    obtain ⟨k,t⟩ := x
    erw [Split.routed,Split.wired_out z.split z.pos _ _ q y k t]
    apply Bound.weaken _ hp
    apply columnBound
    · exact getBound _ _ get _
    · intro x h
      exact outputClass z.pos h

private theorem castL {u t l : ℕ} (e : c = l)
    (h : Lift (K hm) u t r b c = Lift (K hm) u t r b l)
    {L : Lift (K hm) u t r b l} (hl : Lifts d L) : Lifts d (h.mpr L) := by
  subst c
  exact hl

private theorem castR {u t l : ℕ} (e : b = l)
    (h : {D : Decoder (K hm) u t r b // DLinear D} = {D : Decoder (K hm) u t r l // DLinear D})
    {L : {D : Decoder (K hm) u t r l // DLinear D}} (hl : Reads d L.val) :
    Reads d (h.mpr L).val := by
  subst b
  exact hl

theorem firstLift (hn : 0 < n) (hr : 0 < r) (size : c+a = a1 false n*r) :
    Lifts (limit false n) (firstMove (K hm) hn hr size).lift := by
  unfold firstMove
  dsimp only
  apply castL size
  exact directional hn hr

theorem lastDecode (hn : 0 < n) (hr : 0 < r) (size : b+a = n*r) :
    Reads (limit true n) (secondMove (K hm) hn hr size).decode := by
  unfold secondMove
  dsimp only
  apply castR size
  exact decodeBound hn hr

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
