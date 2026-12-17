import ThinMatmul.PanelLines

/-!
# Sharing the operations that feed each product gate

Scan the short arrays at every digit word i, then scan the resulting
long arrays in both directions. Corrections read stored marginals.
The product table is identical to the one defined in PanelTable.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal
universe u
variable {D : Type} {d t L M : Nat} {K : Type u} [CommRing K]
  [DecidableEq D] (alpha : Schedule D) (nd : alpha.entries.Nodup) (z : D)
  (ss : List (Mask t)) (C : Word t D → Mask d)
  (S : Scanner alpha t (indices alpha d).length K)
  (T : Scanner alpha d (storage alpha t).length K)
  (μ : Biadditive K K K)
  (X : Word t D → Word d D → K) (Y : Word t D → Mask t → Key d D → K)

def arrays :=
  let A := forwardLines (indices alpha d) S z (fun i h => X h i)
  fun k i => A i k

theorem arrays_eq (hd : alpha.entries.Nodup) (ok : S.Valid L)
    (k : Key t D) (hk : k ∈ storage alpha t) :
    arrays alpha z S X k = storedArray (indices alpha t) X k := by
  funext i
  exact forwardLines_eq _ S hd ok z (fun i h => X h i) i (indices_cover ..) k hk

/-- Store each feed sum once. A transposed packet decoder can read
    the same coordinate many times. -/
def feedTable (R : Key t D → Word t D → Key d D → K) :=
  let rows := (storage alpha t).map fun k =>
    (k, (extra alpha d).map fun r => (r,feed (indices alpha t) (R k) C r))
  fun k r => ScanCircuit.lookup r 0 (ScanCircuit.lookup k [] rows)

theorem feedTable_eq (R : Key t D → Word t D → Key d D → K)
    (k : Key t D) (hk : k ∈ storage alpha t) (i : Word d D) :
    dual alpha (feedTable alpha C R k) i =
      dual alpha (feed (indices alpha t) (R k) C) i := by
  apply total_congr
  intro r hr
  unfold feedTable
  rw [ScanCircuit.lookup_map _ (fun k => (extra alpha d).map fun r =>
      (r,feed (indices alpha t) (R k) C r)) _ hk,
    ScanCircuit.lookup_map _ (feed (indices alpha t) (R k) C) _ hr]

def fastProducts :=
  let hs := indices alpha t
  let xs := indices alpha d
  let A := arrays alpha z S X
  let F := forwardLines (storage alpha t) T z A
  let R := route hs ss Y
  let G := backwardLines (storage alpha t) T (feedTable alpha C R)
  (wires alpha xs hs C).map fun w =>
    let k := w.1
    let val := match w.2 with
      | .inl i => μ.apply (A k i) (G k i)
      | .inr (_,h,m) => μ.apply (F k m) (R k h (hide (compl (C h)) m))
    (w,val)

include nd in
theorem fastProducts_eq (small : S.Valid L) (big : T.Valid M)
    (half : ∀ h, 2*card (C h) = d)
    (far : ∀ j h, h ≠ j → d ≤ 8 * card (diff (C j) (C h))) :
    fastProducts alpha z ss C S T μ X Y =
      products alpha (indices alpha d) (indices alpha t) ss C μ X Y := by
  apply List.map_congr_left
  intro w hw
  obtain ⟨k,hk,hslot⟩ := List.mem_flatMap.mp hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hslot
  have he := arrays_eq alpha z S X nd small k hk
  cases a with
  | inl i =>
    dsimp only [multiplyAt,mainProduct]
    rw [he,backwardLines_eq _ _ big _ _ hk, feedTable_eq _ _ _ _ hk, feed_correct alpha nd _ _ C half]
  | inr p =>
    obtain ⟨j,h,m⟩ := p
    have em : m ∈ storage alpha d := by
      rcases List.mem_append.mp ha with hj|hj
      · simp at hj
      obtain ⟨j',_,hpair⟩ := List.mem_flatMap.mp hj
      obtain ⟨h',hh,hgroup⟩ := List.mem_flatMap.mp hpair
      obtain ⟨m',hm,e⟩ := List.mem_map.mp hgroup
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e) |>.imp_right Prod.mk.inj
      exact storage_covers alpha _ (.inl (groups_stored _ _ _
        (far j' h' (_root_.of_decide_eq_true (List.mem_filter.mp hh).2)) m' hm))
    dsimp only [multiplyAt,correctionProduct]
    rw [forwardLines_eq _ _ nd big _ _ _ hk _ em,he]

end ThinMatmul.Panel
