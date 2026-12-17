import ThinMatmul.ReaderPolicyCharts

/-!
# Agreement on active earlier classes

Changing unused digits need not preserve the selector off the
history in question. The active-reader test suffices to determine
every policy frame along the branch, up to the selected batch.
-/
namespace ThinMatmul.ReaderPolicy
open PackedHistory
variable {R : Type} {l : List Batch} {b : Batch}

theorem choose_congr (a : Fin 3) (h : Held) (l : List Batch) (A : Active R b)
    (x y : R → Bool) (e : a ≠ b.held → ∀ z ∈ A.roots, x z = y z) :
    choose a h l A x = choose a h l A y := by
  by_cases hold : a = b.held
  · simp [choose,hold]
  · simp [choose,hold,List.filter_congr (e hold)]

theorem inspect_active (a : Fin 3) (h : Held) (x y : Bits R)
    (P : Policy R l) (w : History l) (u : List (List R)) (t i : Nat)
    (valid : Matches a h x P w t)
    (same : ∀ j < i, ∀ f, ideal P w u j = some f →
      ∀ z, f.reads a z → y (t+j) z = x (t+j) z) :
    inspect a h y P u t i = ideal P w u i := by
  induction l generalizing u t i with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases i with
    | zero => rfl
    | succ i =>
      have ok : choose a h l A (y t) = some (A.exchange r) :=
        (choose_congr a h l A (y t) (x t) (fun read z hz =>
          same 0 (by omega) ⟨u,b,A.roots⟩ rfl z ⟨read,hz⟩)).trans
            (choose_exact a h x (b := b) (l := l) (A,P) (r,w) t valid)
      rw [inspect,ok,Option.bind_some,ideal]
      apply ih _ _ _ _ _ valid.2.2
      intro j hj f eq z read
      rw [show t+1+j = t+(j+1) by omega]
      exact same (j+1) (by omega) f eq z read

end ThinMatmul.ReaderPolicy

namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader PackedHistory
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

theorem Layout.bits_replace (d : Layout l) (i : Cursor a l) (q : Word l)
    (x : a.D.Labels) (t r : Nat)
    (same : ∀ j, i.index = r → d.time i j = t → (x j).fst = (i.label q j).fst) :
    d.bits (i.replace q x) t r = d.bits q t r := by
  have h (b : Reader K N) (j : Cursor b l) (k : Fin b.m)
      (hr : j.index = r) (ht : d.time j k = t) :
      (j.label (i.replace q x) k).fst = (j.label q k).fst := by
    by_cases e : i.index = j.index
    · obtain ⟨rfl,rfl⟩ := i.equal j e
      rw [Cursor.label_replace]
      exact same k hr ht
    · rw [i.label_replace_other j e]
  rw [Bool.eq_iff_iff,d.iff_class,d.iff_class]
  constructor
  · rintro ⟨b,j,k,hr,ht,hc⟩
    exact ⟨b,j,k,hr,ht,(h b j k hr ht).symm.trans hc⟩
  · rintro ⟨b,j,k,hr,ht,hc⟩
    exact ⟨b,j,k,hr,ht,(h b j k hr ht).trans hc⟩

namespace Setup
variable (s : Setup l)

def Aligned (i : Cursor a l) (k : Fin a.m) (x : a.D.Labels) (w : History s.batches) :=
  ∀ t, t < k → ∀ f, ideal s.policy w [] (s.layout.time i t) = some f →
    f.reads s.leg i.index →
    ((x t).fst = true ↔ i.index ∈ (execute s.policy w)[s.layout.time i t]?.getD [])

theorem aligned (i : Cursor a l) (k : Fin a.m) (q : Word l) (w : History s.batches)
    (e : s.Valid q w) : s.Aligned i k (i.label q) w := by
  intro t _ f ef read
  exact s.exact_class i t q w e f ((s.exact_source i t q w e f).mpr ⟨ef,read⟩)

theorem aligned_earlier (i : Cursor a l) (k : Fin a.m) (x y : a.D.Labels)
    (w : History s.batches) (e : s.Aligned i k x w)
    (before : ReaderResidue.Earlier a.D k x y) : s.Aligned i k y w := by
  intro t ht
  rw [← before t ht]
  exact e t ht

theorem aligned_frame (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (w : History s.batches) (e : s.Valid q w) (x : a.D.Labels) (ok : s.Aligned i k x w)
    (t : Nat) (le : t ≤ s.layout.time i k) :
    s.frame (i.replace q x) t = ideal s.policy w [] t := by
  apply inspect_active s.leg s.held (s.layout.bits q) _ _ _ _ _ _ e
  intro j hj f ef r read
  rw [Nat.zero_add]
  apply s.layout.bits_replace
  intro b er et
  subst r j
  have lt := s.layout.before_digit i b k (Nat.lt_of_lt_of_le hj le)
  exact Bool.eq_iff_iff.mpr ((ok b lt f ef read).trans ((s.aligned i k q w e) b lt f ef read).symm)

theorem aligned_source (i : Cursor a l) (k : Fin a.m) (q q' : Word l)
    (w : History s.batches) (e : s.Valid q w) (e' : s.Valid q' w)
    (x : a.D.Labels) (ok : s.Aligned i k x w)
    (j : Fin a.m) (le : j ≤ k) :
    s.source i j (i.replace q x) = s.source i j (i.replace q' x) := by
  have ht : s.layout.time i j ≤ s.layout.time i k := by
    by_cases eq : j = k
    · subst j; omega
    · exact Nat.le_of_lt (s.layout.ordered i j k (by omega))
  unfold source
  rw [s.aligned_frame i k q w e x ok _ ht,s.aligned_frame i k q' w e' x ok _ ht]

theorem aligned_current (i : Cursor a l) (k : Fin a.m) (q q' : Word l)
    (w : History s.batches) (e : s.Valid q w) (e' : s.Valid q' w)
    (x : a.D.Labels) (ok : s.Aligned i k x w) (n : Nat) (le : n ≤ k.val+1) :
    s.current i (i.replace q x) n = s.current i (i.replace q' x) n := by
  induction n with
  | zero => rw [current,current,Cursor.label_replace,Cursor.label_replace]
  | succ n ih =>
    let j : Fin a.m := ⟨n,by omega⟩
    have early : j ≤ k := by show n ≤ k.val; omega
    change s.current i (i.replace q x) (j.val+1) =
      s.current i (i.replace q' x) (j.val+1)
    rw [s.advance,s.advance,Cursor.label_replace,Cursor.label_replace]
    unfold pick test
    have prior : s.current i (i.replace q x) j.val = s.current i (i.replace q' x) j.val :=
      ih (by omega)
    rw [prior,s.aligned_source i k q q' w e e' x ok j early]

theorem aligned_pick (i : Cursor a l) (k : Fin a.m) (q q' : Word l)
    (w : History s.batches) (e : s.Valid q w) (e' : s.Valid q' w)
    (x : a.D.Labels) (ok : s.Aligned i k x w)
    (j : Fin a.m) (le : j ≤ k) :
    (s.history i k q).pick j x = (s.history i k q').pick j x := by
  simp only [history,le,↓reduceIte,pick,test]
  rw [s.aligned_source i k q q' w e e' x ok j le,
    s.aligned_current i k q q' w e e' x ok j.val (by omega)]

end Setup
end ThinMatmul.ReaderPolicy
