import Adaptive
import RouteDigest
namespace ThinMatmul.LiveChart
open LiveCap (Stamp Site)
open LiveCap.Inventory (Deck glyph stamps splitDeck)
open BlockVariance (Move Tuple Reader)
open BlockVariance.Reader (Space Word Cursor)
open PackedBranch (Job Shapes Dots)
open ReaderPolicy ReaderPolicy.DyadicBlock
open ReaderResidue (Digits Shape)
open IntegralAlgebra (E)
open scoped Classical
noncomputable section
variable {n m s d t : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {p : Cut.Piece u F} {z : Adaptive}
    {es rs ts full pre : List Stamp} {e : Stamp}

@[simp] theorem row_nil (d : Deck s []) (i : Fin s) : deckRow [] d i = [] := rfl

theorem row_cons (d : Deck s (e::es)) (i : Fin s) :
    deckRow (e::es) d i = token (d.1 i) :: deckRow es d.2 i := rfl

theorem row_inj {a b : Deck s es} (h : ∀ i (k : ℕ), (deckRow es a i)[k]? =
    (deckRow es b i)[k]?) : a = b := by
  induction es with
  | nil => exact rfl
  | cons e es ih =>
    apply Prod.ext
    · exact funext fun i => token_inj (Option.some.inj (h i 0))
    · exact ih (fun i k => h i (k+1))

def Keeps (r : Fin s → Prop) (t : ℕ) (a b : Deck s es) : Prop :=
  ∀ i k, k ≠ t ∨ r i → (deckRow es a i)[k]? = (deckRow es b i)[k]?

theorem split_at (eq : full = pre ++ e :: es) (a : Deck s pre)
    (c : Fin s → (glyph e).Slot) (b : Deck s es) (i : Fin s) :
    (deckRow _ ((splitDeck eq).symm (a,c,b)) i)[pre.length]? = some (token (c i)) := by
  subst full
  induction pre with
  | nil => rfl
  | cons _ _ ih => exact ih a.2

theorem keeps_iff (r : Fin s → Prop) (eq : full = pre ++ e :: es) (a b : Deck s pre)
    (c d : Fin s → (glyph e).Slot) (p q : Deck s es) :
    Keeps r pre.length ((splitDeck eq).symm (a,c,p)) ((splitDeck eq).symm (b,d,q)) ↔
    a = b ∧ (∀ i, r i → c i = d i) ∧ p = q := by
  subst full
  induction pre with
  | nil =>
    refine ⟨fun k => ⟨rfl,?_,?_⟩,?_⟩
    · exact fun i hi => token_inj (Option.some.inj (k i 0 (.inr hi)))
    · exact row_inj (fun i t => k i (t+1) (.inl (Nat.succ_ne_zero _)))
    · rintro ⟨_,h,rfl⟩ i (_|k) hk
      · exact congrArg (some ∘ token) (h i (hk.resolve_left (not_not.mpr rfl)))
      · rfl
  | cons z pre ih =>
    constructor
    · intro k
      obtain ⟨a₂,same,tail⟩ := (ih a.2 b.2).mp (fun i t ht =>
        k i (t+1) (ht.imp_left fun h e => h (Nat.succ.inj e)))
      exact ⟨Prod.ext (funext fun i => token_inj (Option.some.inj
        (k i 0 (.inl (Nat.zero_ne_add_one _))))) a₂,same,tail⟩
    · rintro ⟨rfl,h,rfl⟩ i (_|k) hk
      · rfl
      · exact (ih a.2 a.2).mpr ⟨rfl,h,rfl⟩ i k (hk.imp_left fun n e => n (congrArg Nat.succ e))

theorem chosen_at (eq : full = pre ++ e :: es) (a b : Deck s full) (i : Fin s) :
    (deckRow _ (chooseDeck z s full a b) i)[pre.length]? =
    (deckRow _ (if useSecond z e then a else b) i)[pre.length]? := by
  subst full
  induction pre with
  | nil => cases h : useSecond z e <;> simp [chooseDeck,h,row_cons] <;> rfl
  | cons _ _ ih =>
    have h := ih a.2 b.2
    split <;> rename_i eq <;> simp [eq] at h <;> exact h

theorem chosen_eq (a b c d : Deck s full) (i : Fin s) (t : ℕ)
    (h : (deckRow _ a i)[t]? = (deckRow _ c i)[t]?)
    (g : (deckRow _ b i)[t]? = (deckRow _ d i)[t]?) :
    (deckRow _ (chooseDeck z s full a b) i)[t]? =
      (deckRow _ (chooseDeck z s full c d) i)[t]? := by
  induction full generalizing t with
  | nil => rfl
  | cons e es ih =>
    cases t with
    | zero => cases eq : useSecond z e <;> simp only [row_cons,chooseDeck,eq] at * <;> assumption
    | succ t => exact ih a.2 b.2 c.2 d.2 t h g


theorem chosen_held (eq : full = pre ++ e :: es) (r : Fin s → Prop)
    (a b c d : Deck s full) (pick : useSecond z e = true) :
    Keeps r pre.length (chooseDeck z s full a b) (chooseDeck z s full c d) ∧
      chooseDeck z s full b a = chooseDeck z s full d c ↔ Keeps r pre.length a c ∧ b = d := by
  have forward (a b c : Deck s full) (h : Keeps r pre.length a c) :
      Keeps r pre.length (chooseDeck z s full a b) (chooseDeck z s full c b) ∧
        chooseDeck z s full b a = chooseDeck z s full b c := by
    refine ⟨fun i t ht => chosen_eq _ _ _ _ i t (h i t ht) rfl, row_inj (fun i t => ?_)⟩
    by_cases atTime : t = pre.length
    · subst t
      rw [chosen_at eq,chosen_at eq,pick]; rfl
    · exact chosen_eq _ _ _ _ i t rfl (h i t (.inl atTime))
  constructor
  · rintro ⟨h,e⟩
    have g := forward _ (chooseDeck z s full b a) (chooseDeck z s full c d) h
    rw [choose_twice,choose_twice,e,choose_twice,choose_twice] at g
    exact g
  · rintro ⟨h,rfl⟩;exact forward _ _ _ h


theorem chosen_other (eq : full = pre ++ e :: es) (r : Fin s → Prop)
    (a b c d : Deck s full) (pick : useSecond z e = false) :
    Keeps r pre.length (chooseDeck z s full a b) (chooseDeck z s full c d) ∧
      chooseDeck z s full b a = chooseDeck z s full d c ↔ Keeps r pre.length b d ∧ a = c := by
  have forward (a b d : Deck s full) (h : Keeps r pre.length b d) :
      Keeps r pre.length (chooseDeck z s full a b) (chooseDeck z s full a d) ∧
        chooseDeck z s full b a = chooseDeck z s full d a := by
    refine ⟨fun i t ht => chosen_eq _ _ _ _ i t rfl (h i t ht), row_inj (fun i t => ?_)⟩
    by_cases atTime : t = pre.length
    · subst t
      rw [chosen_at eq,chosen_at eq,pick]; rfl
    · exact chosen_eq _ _ _ _ i t (h i t (.inl atTime)) rfl
  constructor
  · rintro ⟨h,e⟩
    have g := forward (chooseDeck z s full b a) _ _ h
    rw [choose_twice,choose_twice,e,choose_twice,choose_twice] at g
    exact g
  · rintro ⟨h,rfl⟩;exact forward _ _ _ h

end
end ThinMatmul.LiveChart
