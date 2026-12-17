import PlaceWireGroup
import GroupSizeCarry
import ChainBillCore

/-! Sizes at the two ends of a genuine X step. Positivity follows from
the suffix of the restriction. In particular, projecting away the
spectators or the returned digits cannot increase the number of rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedHistory (Batch)
open PackedBranch (Job Group Shapes config batches Dots finalDots)
open PackedFourier (loan Ticket leftover pay)
open SingleRun (issued price ranks)
open MultiState (Shape Coord schedule Split)
open PackedDigit (cross_length)
open GroupSize (xs Positive)
open BatchRestriction (axes)
variable {n s k I U V D : ℕ} {bs : List (List Job)}

theorem schedule_pos {f : Fin s → ℕ}
    (a : 0 < I) (b : 0 < U) (c : 0 < V) (e : ∀ i, 0 < f i) :
    0 < (schedule I U V f).length := by
  have h : (⟨0,a⟩,⟨0,b⟩,⟨0,c⟩,fun _ => 0) ∈ schedule I U V f :=
    MultiState.scheduled.mpr e
  exact List.length_pos_of_mem h

theorem copies_le {f : Fin s → ℕ} (p : 0 < (schedule I U V f).length) :
    I ≤ (schedule I U V f).length := by
  rw [schedule,cross_length,List.length_finRange] at p ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left p)

theorem roots_le (π : Split D s k) : s ≤ D := by
  let f := fun i : Fin s => π.pos (.inl i)
  have inj : Function.Injective f := by
    intro i j h
    have eq := congrArg π.read h
    simpa only [f,π.at_pos,Sum.inl.injEq] using eq
  simpa using Fintype.card_le_of_injective f inj

abbrev spectators (s n : ℕ) (V : Dots) (E : Shapes k) :=
  xs (config 1 (leftover V (loan s n)) E)

noncomputable def tailDots (n s : ℕ) (bs : List (List Job)) :=
  finalDots (n^50) bs (loan s n)

abbrev startRows (n I : ℕ) (F : Shapes s) :=
  xs (config I (loan s n) F)

noncomputable abbrev innerRows (n I : ℕ) (bs : List (List Job)) (G : Shapes s) :=
  xs (config (I / price n (batches bs)) (tailDots n s bs) G)

noncomputable abbrev endRows (n I : ℕ) (bs : List (List Job)) (G : Shapes s) :=
  targets n (batches bs) 0 (I / price n (batches bs))
    (tailDots n s bs 2) (tailDots n s bs 1) (Shape.x ∘ G)

theorem end_length (n I : ℕ) (bs : List (List Job)) (G : Shapes s) :
    (endRows n I bs G).length =
    (xs (config (issued n I (batches bs)) (SingleRun.returned s n bs) G)).length := by
  simp only [endRows,targets,xs,config,schedule,cross_length,List.length_finRange]
  rw [PackedHistory.all_length,Nat.mul_comm (I / _)]
  rfl

theorem inner_le {G : Shapes s} (h : 0 < (endRows n I bs G).length) :
    (innerRows n I bs G).length ≤ (endRows n I bs G).length := by
  simp only [endRows,innerRows,xs,targets,config,schedule,cross_length,List.length_finRange]
    at h ⊢
  have x := Nat.pos_of_mul_pos_left h
  have y := Nat.pos_of_mul_pos_left x
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right h))) (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right x)))
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
        (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right y)))))

theorem atEnd (π : Split D s k) (I : ℕ) (V : Dots) (bs : List (List Job))
    (G : Shapes s) (E : Shapes k) :
    (endRows n I bs G).length * (spectators s n V E).length =
    (xs (config (issued n I (batches bs)) (pay n V ⟨s,bs⟩) (π.join G E))).length := by
  rw [end_length,← cross_length]
  exact GroupSize.split_length π _ _ _ _ _ Shape.x G E

theorem atStart (π : Split D s k) (I : ℕ) (V : Dots) (n : ℕ)
    (F : Shapes s) (E : Shapes k) :
    (startRows n I F).length * (spectators s n V E).length ≤
    (xs (config I V (π.join F E))).length := by
  rw [← cross_length]
  exact (GroupSize.portion_le ℤ π I V (loan s n) F E).1

theorem left_size {A : ℕ} {D : MultiState.Config s}
    (p : Positive D) (r : (Initial.radius n+1)^k * (xs D).length ≤ A) :
    0 < (xs D).length ∧ (xs D).length ≤ A :=
  ⟨schedule_pos p.copies p.xy p.zx (fun i => (p.live i).1),
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))).trans r⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
