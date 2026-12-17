import ThinMatmul.PackedLinkNatural
import ThinMatmul.WindowSum

/-!
Read classes only on active positions of reader batches. Their
chronological list is exactly the binary-word component of the
placement map. Inside each class all digit indices remain free.
-/
namespace ThinMatmul.PackedLink
open Lean.Grind PackedHistory ReaderPolicy
open PackedRestriction (Observations Dot Slot locate)
open BlockVariance BlockVariance.Reader WindowShear
universe u
variable {K : Type u} [CommRing K] {s N B : Nat} {b : Batch} {bs : List Batch}
  {l : List (Reader K N)}

def label (z : Bool) : Fin 4 := if z then 3 else 0

theorem label_eq (x : Bool) (y : Prop) [Decidable y] :
    label x = (if y then (3:Fin 4) else 0) ↔ (x = true ↔ y) := by
  cases x <;> by_cases h : y <;> simp [label,h]

theorem active_word (A : Active Nat b) (r : Rank b) (x : Nat → Bool) :
    A.roots.map (fun i => label (x i)) = List.ofFn (A.labels r) ↔
      ∀ i ∈ A.roots, x i = true ↔ i ∈ A.exchange r := by
  have roots : List.ofFn A.root = A.roots := by
    apply List.ext_getElem
    · rw [List.length_ofFn,A.size]
    · intros; rw [List.getElem_ofFn]; rfl
  have eq : List.ofFn (A.labels r) =
      A.roots.map (fun i => if i ∈ A.exchange r then (3:Fin 4) else 0) := by
    rw [← roots,List.map_ofFn]; rfl
  rw [eq,List.map_inj_left]
  simp only [label_eq]

def seen (a : Fin 3) (x : Bits Nat) :
    {bs : List Batch} → Policy Nat bs → History bs → Nat → Observations
  | [], _, _, _ => []
  | b::_, (A,P), (r,w), t =>
    let later := seen a x (P (A.exchange r)) w (t+1)
    if a = b.held then later else A.roots.map (fun i => label (x t i)) :: later

theorem seen_iff (a : Fin 3) (x : Bits Nat) (P : Policy Nat bs) (w : History bs) (t : Nat) :
    seen a x P w t = PackedRestriction.observed a P w ↔ Branches a x P w t := by
  induction bs generalizing t with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    by_cases e : a = b.held
    · subst a; simp [seen,PackedRestriction.observed,Branches,ih]
    · simp [seen,PackedRestriction.observed,Branches,e,active_word,ih]

def atSlot (s₀ : Setup l) (B : Nat) (P : Policy (Fin s) bs) (a : Fin 3) (u : Slot) :
    Setup l where
  leg := a
  held := ReaderPolicy.decode B u.1
  batches := bs
  policy := natural P
  layout := s₀.layout
  other := s₀.other
  shift := s₀.shift
  entry := s₀.entry

def classes (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3) (w : History bs)
    (q : Word l) := seen a (s₀.layout.bits q) (natural P) w 0

theorem classes_iff (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3) (w : History bs)
    (q : Word l) :
    classes s₀ P a w q = PackedRestriction.observed a P w ↔
      Branches a (s₀.layout.bits q) (natural P) w 0 := by
  rw [classes,← observed_nat,seen_iff]

theorem valid_placement (hb : 4 ≤ B) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (w : History bs) (d : Dot) (q : Word l) :
    let y := locate B a P (w,d)
    (atSlot s₀ B P a y.2).Valid q w ↔ classes s₀ P a w q = y.1 := by
  let S := atSlot s₀ B P a (locate B a P (w,d)).2
  constructor
  · intro h
    exact (classes_iff ..).mpr (S.branches_valid q w h)
  · intro h
    exact S.valid_packed hb empty q w rfl ((classes_iff ..).mp h)

theorem recovered (hb : 4 ≤ B) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (w : History bs) (d : Dot) (q : Word l)
    (h : (atSlot s₀ B P a (locate B a P (w,d)).2).Valid q w) :
    PackedRestriction.recover B a (natural P) (classes s₀ P a w q,
      (locate B a P (w,d)).2) = some (w,d) := by
  rw [(valid_placement hb s₀ P a w d q).mp h]
  exact recover_nat hb _ _ _

end ThinMatmul.PackedLink
