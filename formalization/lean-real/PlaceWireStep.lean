import PlaceWireComplete

/-! At an actual step the two boundaries supply all nonemptiness
hypotheses. The charge measured here is dominated by exactly the
summand used in Paid.lookups. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedBranch (Job Group Shapes batches config Dots)
open PackedFourier (Ticket loan Chain trace roll pay)
open GroupSize (xs Positive)
open MultiState (Shape Split)
open SingleRun (issued Three)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved lengthAt needed maxBits)
variable {n d μ p m s L H a k : ℕ} {plain : Bool} {T : Three n d μ}
  {bs : List (List Job)} {π : Split s a k} {E : Shapes k} {F G : Shapes a}

noncomputable def measured (n I : ℕ) (V : Dots) (E : Shapes k)
    (bs : List (List Job)) (F G : Shapes a) :=
  let l := batches bs
  let f := Shape.x ∘ G
  let u := (spectators a n V E).length
  let J := I / SingleRun.price n l
  let X := tailDots n a bs 2
  let Y := tailDots n a bs 1
  let zs := endRows n I bs G
  let fee := rankFee l.length zs.length (readFee n zs.length.log2)
  let p := fun k : School n u l => (selector 0 J X Y f k).value
  let result := generate bs (lanes n u l) p fee
  let c := orders n u l 0 J X Y f
  let w := totals (choose 0 f) c.entries
  let v := fullOrder n u l 0 J X Y f fee
  let pz := prepare (J*(PackedHistory.all l).length)
     (X*(PackedRestriction.box (SingleRun.right n l 2) (arity n l)).length)
     (Y*(PackedRestriction.box (SingleRun.right n l 1) (arity n l)).length) f
  result.bits + w.bits + v.bits +
    (prepare I (loan a n 2) (loan a n 1) (Shape.x ∘ F)).bits +
    (prepare J X Y f).bits + pz.bits

theorem inner_positive {I : ℕ} (h : 0 < (endRows n I bs G).length) :
    0 < (innerRows n I bs G).length := by
  simp only [innerRows,endRows,xs,targets,config,MultiState.schedule,
    PackedDigit.cross_length,List.length_finRange] at h ⊢
  have x := Nat.pos_of_mul_pos_left h
  have y := Nat.pos_of_mul_pos_left x
  exact Nat.mul_pos (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h))
    (Nat.mul_pos (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right x))
    (Nat.mul_pos (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right y))
      (Nat.pos_of_mul_pos_left y)))

variable (b : Packed L T plain) {w : needed n T.lists → ℕ}
  (R : Reserved n H (lengthAt n T.lists) p m w)
  {g : Group a (n^50) bs (loan a n) F G}

include R in
theorem measured_le {I : ℕ} {V : Dots}
    (seen : Occurs g b.path.built.path)
    (before : Positive (config I V (π.join F E)))
    (after : Positive (config (issued n I (batches bs)) (pay n V ⟨a,bs⟩) (π.join G E))) :
    measured n I V E bs F G ≤ 5*stepFee n I V E bs F G := by
  have hx : 0 < (startRows n I F).length := by
    apply schedule_pos before.copies
    · exact Nat.pow_pos (by decide : 0 < 2)
    · exact Nat.pow_pos (by decide : 0 < 2)
    · intro j
      have h := (before.live (π.pos (.inl j))).1
      simpa only [Function.comp_apply,config,Split.join,π.at_pos,Sum.elim_inl] using h
  have h := schedule_pos after.copies after.xy after.zx
    (f:=Shape.x ∘ π.join G E) (fun i => (after.live i).1)
  have hz : 0 < (endRows n I bs G).length :=
    Nat.pos_of_mul_pos_right ((atEnd (n:=n) π I V bs G E).symm ▸ h :
      0 < (endRows n I bs G).length * (spectators a n V E).length)
  have hl := b.belongs (batches bs) (List.mem_map_of_mem
      (f:=fun z : Ticket => batches z.blocks) seen.mem)
  exact complete b R seen hl after.copies (spectators a n V E).length
    (I / SingleRun.price n (batches bs)) (loan a n 2) (loan a n 1) 0
    (Shape.x ∘ G) (Shape.x ∘ F) hx (inner_positive hz) hz

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
