import RouteCell

namespace ThinMatmul.LiveCap.Inventory.Transport
open ReaderSwap ReaderResidue Copies
noncomputable section
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} [Lean.Grind.CommRing A] [Lean.Grind.CommRing B]
  (f : Copies.Hom A B) {I : Type} {s q : Bool} {n d h : ℕ}
  {hd : 0 < d} {t : Fin d}

theorem sub (a b : A) : f.map (a-b) = f.map a - f.map b := by
  have e := f.add (a-b) b
  rw [show a-b+b=a by grind] at e
  grind

theorem total (l : List I) (x : I → A) :
    f.map (Panel.total l x) = Panel.total l (fun i => f.map (x i)) :=
  Panel.through_total _ _ _ f.add

theorem choose (p : Prop) [Decidable p] (x y : A) :
    f.map (if p then x else y) = if p then f.map x else f.map y := by split <;> rfl

theorem select (p : Prop) [Decidable p] (x : p → A) (y : ¬p → A) :
    f.map (if h : p then x h else y h) =
      if h : p then f.map (x h) else f.map (y h) := by split <;> rfl

theorem delta [DecidableEq I] (x : I) :
    f.map ∘ MultiTensor.delta x = MultiTensor.delta x := by
  funext z
  simp only [Function.comp_apply, MultiTensor.delta,choose,f.zero,f.one]

theorem ordinary (hn : 0 < n) (x : OrdGrid s n hd h t → A) :
    f.map ∘ (ordinaryMatrix A s hn hd h t).f x =
      (ordinaryMatrix B s hn hd h t).f (f.map ∘ x) := by
  funext z
  change f.map ((ordinaryIso A s hn hd h t).run x z) =
    (ordinaryIso B s hn hd h t).run _ z
  simp only [ordinary_run,project,synthesis,fillChild,atPivot,directions,ReaderSwap.read,BinarySplit.U,
    PolynomialSplit.sub_at,PolynomialSplit.shift,Function.comp_apply,sub,select,choose,f.zero]

theorem exchange (hn : 0 < n) (dv : d ∣ h) (x : ExGrid s n hd h t → A) :
    f.map ∘ (exchangeMatrix A s hn hd dv t).g x =
      (exchangeMatrix B s hn hd dv t).g (f.map ∘ x) := by
  funext z
  change f.map ((exchangeIso A s hn hd dv t).undo x z) =
    (exchangeIso B s hn hd dv t).undo _ z
  simp only [exchange_undo,quotient,shifted,directions,ReaderSwap.read,Function.comp_apply,
    total,sub,select,choose,f.zero]
  rfl

theorem lower (hn : 0 < n) (x : Local false false n → A) (z : Local false true n) :
    f.map (lowerOff hn x z) = lowerOff hn (f.map ∘ x) z := by
  simp only [lowerOff,atPivot,synthesis,BinarySplit.U,ordinaryInput,PolynomialSplit.sub_at,
    PolynomialSplit.shift,Function.comp_apply,sub,select,choose,f.zero]

theorem upper (hn : 0 < n) (x : Local true true n → A) (z : Local true false n) :
    f.map (upperOff hn x z) = upperOff hn (f.map ∘ x) z := by
  simp only [upperOff, ReaderSwap.inverseTranspose,lowerInv,exchangeFunctional,
    ordinaryUnit,pack,quotient,shifted,directions,ReaderSwap.read,Function.comp_apply,
    total,sub,select,choose,f.zero,f.one,f.add,f.mul]
  apply Panel.total_congr
  intro i _
  apply Panel.total_congr
  intro j _
  congr 1
  apply Panel.total_congr
  intro r _
  simp only [shifted,pack,directions,ReaderSwap.read]


theorem oriented [DecidableEq I] (s : Bool)
    (a : SpareCopies.Iso A I) (b : SpareCopies.Iso B I)
    (go : (∀ x, f.map ∘ a.f x = b.f (f.map ∘ x)) ∨
          (∀ x, f.map ∘ a.g x = b.g (f.map ∘ x))) (x y : I) :
    f.map (Site.oriented s a x y) = Site.oriented s b x y := by
  have fg : (∀ x, f.map ∘ a.f x = b.f (f.map ∘ x)) ∧
      (∀ x, f.map ∘ a.g x = b.g (f.map ∘ x)) := by
    rcases go with go|go
    · refine ⟨go,fun x => ?_⟩
      have e := go (a.g x)
      rw [a.fg] at e
      rw [e,b.gf]
    · refine ⟨fun x => ?_,go⟩
      have e := go (a.f x)
      rw [a.gf] at e
      rw [e,b.fg]
  unfold Site.oriented
  split
  · exact congrFun ((fg.2 _).trans (congrArg b.g (delta f y))) x
  · exact congrFun ((fg.1 _).trans (congrArg b.f (delta f x))) y

theorem diag (hn : 0 < n) (dv : d ∣ h) (r : Fine hd h t)
    (x z : Local s q n) :
    f.map (Site.diagEntry A s q hn dv r x z) =
      Site.diagEntry B s q hn dv r x z := by
  cases q
  · exact oriented f s _ _ (.inl (ordinary f hn)) _ _
  · exact oriented f s _ _ (.inr (exchange f hn dv)) _ _

theorem spill (hn : 0 < n) (x : Local s s n) (z : Local s (!s) n) :
    f.map (off hn s (MultiTensor.delta x) z) = off hn s (MultiTensor.delta x) z := by
  cases s
  · rw [off,off,lower,delta]
  · rw [off,off,upper,delta]

theorem corner (hn : 0 < n) (dv : d ∣ h) (r : Fine hd h t)
    (q b : Bool) (x : Local s q n) (z : Local s b n) :
    f.map (Site.corner A s q b hn dv r x z) =
      Site.corner B s q b hn dv r x z := by
  simp only [Site.corner,select,diag,spill,f.zero]


end
end ThinMatmul.LiveCap.Inventory.Transport
