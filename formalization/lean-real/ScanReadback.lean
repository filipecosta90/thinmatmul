import ScanCoeff
import ScanPacket

set_option autoImplicit false

/-! The decoder is chosen once per requested row. It works for every batch,
including the final zero-padded batch, and for every output coefficient. -/
namespace ThinMatmul.SharedScan
open Polynomial PacketRecovery CyclicScans
noncomputable section
variable {d m B : ℕ} {I : Fin d → Type} {K : Type} {γ R : ℝ}
  (hd : 0 < d) (hm : 0 < m) (s : ∀ i, I i → ℝ) (b : Pack d (γ/R))

def encoded [CommRing K] (X : Fin B → (Fin d → Fin m) → K)
    (q : Fin (batchCount B b.w)) (u : Symbol d b.D) (z : Fin d → Fin m) :=
  b.E.eval (fun j => batchInputs X q j z) u

def Reads [CommRing K] (A : ∀ i, I i → Fin m → K)
    (f : ∀ i, (Fin m → K) → I i → K) (r : ∀ i, I i) : Prop :=
  ∃ (p : RecursivePacket.Plan b.w) (pick : Fin (4*b.w) → Symbol d b.D),
    p.cost ≤ 96*b.w ∧ ∀ (n : Fin B),
    ∃ (q : Fin (batchCount B b.w)) (j : Fin b.w), ∀ X : Fin B → (Fin d → Fin m) → K,
      p.eval ((fun u : Symbol d b.D => output hd s f u.1.val (encoded b X q u) hm r) ∘ pick) j =
        evaluate A r (X n)

theorem reads [CommRing K] (hR : 0 < R) (cap : ∀ i r, s i r ≤ R)
    (A : ∀ i, I i → Fin m → K) (f : ∀ i, (Fin m → K) → I i → K) (hf : applies A f)
    (r : ∀ i, I i) (high : (d:ℝ)*γ ≤ ∑ i, s i (r i)) :
    Reads (B := B) hd hm s b A f r := by
  obtain ⟨p,pick,cost,ok⟩ := b.recover A r _ (enough_starts hd s hR cap r high)
  refine ⟨p,pick,cost,?_⟩
  intro n
  obtain ⟨q,j,eq⟩ := batch_read (V := (Fin d → Fin m) → K) b.hw n
  refine ⟨q,j,fun X => ?_⟩
  have e := ok (batchInputs X q)
    (fun u => output hd s f u.1.val (encoded b X q u) hm r)
    (fun u hu => output_eq hd s f _ (encoded b X q u) A hf hm r hu)
  simp only [e, eq X]

def ReadsCoefficients [Field K] (A : ∀ i, I i → Fin m → K[X]) (r : ∀ i, I i) : Prop :=
  ∃ (p : RecursivePacket.Plan b.w) (pick : Fin (4*b.w) → Symbol d b.D),
    p.cost ≤ 96*b.w ∧ ∀ (n : Fin B),
    ∃ (q : Fin (batchCount B b.w)) (j : Fin b.w), ∀ (X : Fin B → (Fin d → Fin m) → K) (k : ℕ),
      p.eval ((fun u : Symbol d b.D =>
        (output hd s (mult A) u.1.val (fun z => C (encoded b X q u z)) hm r).coeff k) ∘ pick) j =
        (evaluate A r (fun z => C (X n z))).coeff k

theorem reads_coefficients [Field K] (hR : 0 < R) (cap : ∀ i r, s i r ≤ R)
    (A : ∀ i, I i → Fin m → K[X]) (r : ∀ i, I i) (high : (d:ℝ)*γ ≤ ∑ i, s i (r i)) :
    ReadsCoefficients (B := B) hd hm s b A r := by
  obtain ⟨p,pick,cost,ok⟩ := b.decode _ (enough_starts hd s hR cap r high)
  refine ⟨p,pick,cost,?_⟩
  intro n
  obtain ⟨q,j,eq⟩ := batch_read (V := (Fin d → Fin m) → K) b.hw n
  refine ⟨q,j,fun X k => ?_⟩
  let v := fun u : Symbol d b.D =>
    (output hd s (mult A) u.1.val (fun z => C (encoded b X q u z)) hm r).coeff k
  have e := ok (fun l => (evaluate A r (fun z => C (batchInputs X q l z))).coeff k) v (by
    intro u hu
    unfold v
    rw [output_eq hd s (mult A) _ _ A (fun _ _ _ => rfl) hm r hu]
    exact encode_coeff b.E A r (batchInputs X q) u k)
  change p.eval (v ∘ pick) j = _
  simp only [e, eq X]

end
end ThinMatmul.SharedScan
