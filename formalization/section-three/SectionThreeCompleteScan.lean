import SectionThreeCollect
import SectionThreeEncode
import SectionThreeAttempt
import SectionThreeDecode

/-! Compile a polynomial scan to one register network by appending
the encoder, every cyclic attempt, and all chosen decoders. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
namespace ThinMatmul.SectionThree
open GroupedRect SharedScan PacketRecovery Finset Polynomial
noncomputable section
variable {I K : Type} [Field K] {d B D m : ℕ} {γ : ℝ}

private theorem pay {z g f a r u v w : ℕ} (h : z ≤ g + 8*(r*w)) (j : g ≤ f + 4*(r*v)) (k : f ≤ a + 2*(r*u)) :
    z ≤ a + 8*(r*(u+v+w)) := by
  rw [Nat.mul_add r,Nat.mul_add r]
  omega

theorem complete_scan (A : Bank K I) (hd : 0 < d) (hm : 0 < m)
    (s : Fin d → Fin m → ℝ) (pack : Pack d (γ/1))
    (M : Fin d → Fin m → Fin m → K[X]) (deg : ∀ i y t, (M i y t).natDegree ≤ D)
    (X : (I → K) → Fin B → Word d m → K) (ins : ∀ n z, A.Has (fun x => X x n z))
    (reads : ∀ r : Word d m, (d:ℝ)*γ ≤ ∑ i, s i (r i) →
      ReadsCoefficients (B:=B) hd hm s pack M r) :
    A.Builds (8 * bill hd s m B γ pack (fun _ j => layerWork m m D j) (d*D+1))
      (Answers X M s γ D) := by
  obtain ⟨F,cf,af,enc⟩ := encode pack m A X ins
  let done := fun (G : Bank K I) (j : Fin (batchCount B pack.w) × Symbol d pack.D) =>
    ∀ r k, G.Has (fun x => (output hd s (mult M) j.2.1.val
      (fun z => C (encoded pack (X x) j.1 j.2 z)) hm r).coeff k)
  obtain ⟨G,cg,fg,out⟩ := collect (J := Fin (batchCount B pack.w) × Symbol d pack.D) F (fun j => 4*scanCost hd s D j.2.1.val) done
    (fun _ _ keep _ made r k => keep _ (made r k))
    (fun j T keep => attempt T hd hm s M deg j.2.1.val
      (fun x z => encoded pack (X x) j.1 j.2 z) (fun z => keep _ (enc j.1 j.2 z)))
  obtain ⟨Z,cz,gz,result⟩ := decode_bank (D:=D) G hd hm s pack M X reads
    (fun q u r _ k _ => out (q,u) r k)
  refine ⟨Z,?_,Bank.thenKeep af (Bank.thenKeep fg gz),result⟩
  rw [starts_total] at cg
  exact pay cz cg cf

end
end ThinMatmul.SectionThree
