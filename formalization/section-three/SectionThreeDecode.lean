import SectionThreeRead
import ThinMatmul.GroupedRectBankMany

/-! Compile packet repairs and apply a single decoder to each batch,
row and coefficient of the scan. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
namespace ThinMatmul.SectionThree
open Polynomial Finset SharedScan PacketRecovery CyclicScans GroupedRect Transpose
noncomputable section
variable {K I J O : Type} [Field K] {w d m B D : ℕ} {γ : ℝ}

namespace Decoder
open PacketPeeling RecursivePacket

def subtract (K : Type) : Network K Bool Unit where
  Reg := Bool
  eqReg := inferInstance
  regs := Schedule.bits
  distinct := by decide
  inputs := Schedule.bits
  outputs := Dense.one
  inDistinct := by decide
  outDistinct := by simp [Dense.one]
  input := id
  output _ := false
  gates := [.sub false true]

theorem minus (A : Bank K I) (x y : (I → K) → K) (hx : A.Has x) (hy : A.Has y) :
    A.Builds 3 (fun T => T.Has (fun a => x a - y a)) := by
  let X (a : I → K) (z : Bool) := if z then y a else x a
  obtain ⟨T,h,keep,out⟩ := A.call (subtract K) X (by
    intro z
    cases z
    · exact hx
    · exact hy)
  refine ⟨T,h,keep,?_⟩
  have eq : (fun a => (subtract K).eval (X a) ()) = fun a => x a - y a := by
    funext a
    change 0 + x a - (0 + y a) = _
    simp
  exact eq ▸ out ()

theorem difference (A : Bank K I) (l : List J) (x : (I → K) → J → K)
    (y : (I → K) → K) (hx : ∀ j, A.Has (fun a => x a j)) (hy : A.Has y) :
    A.Builds (3*l.length) (fun T => T.Has (fun a => y a - (l.map (x a)).sum)) := by
  induction l generalizing A y with
  | nil => exact ⟨A,by simp,A.self,by simpa using hy⟩
  | cons j l ih =>
    obtain ⟨T,c,at',t⟩ := minus A y (fun a => x a j) hy (hx j)
    obtain ⟨F,e,tf,f⟩ := ih T _ (fun i => at' _ (hx i)) t
    refine ⟨F,by rw [List.length_cons]; omega,Bank.thenKeep at' tf,?_⟩
    simpa only [List.map_cons,List.sum_cons,sub_add_eq_sub_sub] using f

theorem peeling [DecidableEq J] (A : Bank K I) (l : List (Repair J O))
    (x : (I → K) → J → K) (y : (I → K) → O → K)
    (hx : ∀ i, A.Has (fun a => x a i)) (hy : ∀ i, A.Has (fun a => y a i)) :
    A.Builds (3*PacketPeeling.work l) (fun T => ∀ i,
      T.Has (fun a => PacketPeeling.run (y a) l (x a) i)) := by
  induction l generalizing A x with
  | nil => exact ⟨A,Nat.le_add_right ..,A.self,hx⟩
  | cons g l ih =>
    let z := fun a => y a g.check - (g.sources.map (x a)).sum
    obtain ⟨T,c,at',t⟩ := difference A g.sources x (fun a => y a g.check) hx (hy _)
    have u (i : J) : T.Has (fun a => PacketPeeling.update (x a) g.dst (z a) i) := by
      by_cases hi : i = g.dst
      · simp only [PacketPeeling.update,hi,ite_true]; exact t
      · simp only [PacketPeeling.update,ite_eq_right hi]; exact at' _ (hx i)
    obtain ⟨F,e,tf,f⟩ := ih T (fun a => PacketPeeling.update (x a) g.dst (z a)) u
      (fun j => at' _ (hy j))
    refine ⟨F,?_,Bank.thenKeep at' tf,f⟩
    unfold PacketPeeling.work at e ⊢
    rw [List.map_cons,List.sum_cons]
    omega

theorem compile (A : Bank K I) (P : RecursivePacket.Plan w)
    (v : (I → K) → Fin (4*w) → K) (ins : ∀ i, A.Has (fun a => v a i)) :
    A.Builds (3*P.cost) (fun T => ∀ j, T.Has (fun a => P.eval (v a) j)) := by
  induction P generalizing A with
  | one => exact ⟨A,Nat.le_add_right ..,A.self,fun _ => ins 0⟩
  | @join n y P x ih =>
    obtain ⟨T,c,at',t⟩ := peeling A y (fun a => v a ∘ middle) (fun a => v a ∘ last)
      (fun _ => ins _) (fun _ => ins _)
    obtain ⟨F,e,tf,f⟩ := ih T _ t
    obtain ⟨G,l,fg,out⟩ := peeling F x (fun a => v a ∘ first) _
      (fun _ => tf _ (at' _ (ins _))) f
    exact ⟨G,by rw [Plan.cost]; omega,Bank.thenKeep at' (Bank.thenKeep tf fg),out⟩

end Decoder

/-- All outputs of one decoder are retained, so the decoder is called
once per batch, high row and degree, independently of the batch width. -/
theorem decode_bank (A : Bank K I) (hd : 0 < d) (hm : 0 < m)
    (s : Fin d → Fin m → ℝ) (pack : Pack d (γ/1)) (M : Fin d → Fin m → Fin m → K[X])
    (X : (I → K) → Fin B → Word d m → K)
    (reads : ∀ r : Word d m, (d:ℝ)*γ ≤ ∑ i, s i (r i) →
      ReadsCoefficients (B:=B) hd hm s pack M r)
    (ready : ∀ (q : Fin (batchCount B pack.w)) (u : Symbol d pack.D),
      ∀ r : Word d m, (d:ℝ)*γ ≤ ∑ i, s i (r i) → ∀ k ≤ d*D,
        A.Has (fun x => (SharedScan.output hd s (mult M) u.1.val
          (fun z => C (encoded pack (X x) q u z)) hm r).coeff k)) :
    A.Builds (8 * (batchCount B pack.w * (96*pack.w * (selected s γ * (d*D+1)))))
      (fun F => ∀ n : Fin B, ∀ r : Word d m, (d:ℝ)*γ ≤ ∑ i, s i (r i) → ∀ k ≤ d*D,
        F.Has (fun x => (evaluate M r (fun z => C (X x n z))).coeff k)) := by
  classical
  let High := {r : Word d m // (d:ℝ)*γ ≤ ∑ i, s i (r i)}
  let Job := Fin (batchCount B pack.w) × High × Fin (d*D+1)
  have h (r : High) := reads r.val r.property
  unfold ReadsCoefficients at h
  choose dec pick cost out using h
  let V (x : I → K) (a : Job) (u : Symbol d pack.D) :=
    (SharedScan.output hd s (mult M) u.1.val
      (fun z => C (encoded pack (X x) a.1 u z)) hm a.2.1.val).coeff a.2.2.val
  let Y (x : I → K) (a : Job) := (dec a.2.1).eval (V x a ∘ pick a.2.1)
  let jobs := (univ : Finset Job).toList
  have one (a : Job) (_ : a ∈ jobs) (T : Bank K I) (kept : A.Keeps T) :
      T.Builds (2*(4*(96*pack.w))) (fun F => ∀ j, F.Has (fun x => Y x a j)) := by
    obtain ⟨F,c,keep,e⟩ := Decoder.compile T (dec a.2.1) (fun x => V x a ∘ pick a.2.1)
      (fun j => kept _ (ready a.1 (pick a.2.1 j) a.2.1.val a.2.1.property a.2.2.val
        (Nat.le_of_lt_succ a.2.2.isLt)))
    exact ⟨F,by have := cost a.2.1; omega, keep, e⟩
  obtain ⟨F,c,keep,has⟩ := A.repeatCalls jobs (4*(96*pack.w)) Y one
  refine ⟨F,?_,keep,?_⟩
  · have len : jobs.length = batchCount B pack.w * (selected s γ * (d*D+1)) := by
      simp only [jobs,length_toList,card_univ,Job,Fintype.card_prod,Fintype.card_fin]
      rfl
    rw [len] at c
    exact c.trans (le_of_eq (by ring))
  intro n r hr k hk
  let i : High := ⟨r,hr⟩
  obtain ⟨q,j,get⟩ := out i n
  let a : Job := (q,i,⟨k,Nat.lt_succ_of_le hk⟩)
  obtain ⟨z,hz⟩ := has a (by simp [jobs]) j
  exact ⟨z,fun x => (hz x).trans (get (X x) k)⟩

end
end ThinMatmul.SectionThree
