import ThinMatmul.PanelPlan

/-!
# An unconditional product bound for a narrow rectangular panel

The panel width can be any positive integer n. The argument uses
a power of two above n for the request masks and pads both matrix
dimensions. No divisibility or perfect-power condition remains.
-/

namespace ThinMatmul.Panel
open ThinMatmul.Universal Lean.Grind
universe u v w
variable {p a b n Q s m t d : Nat}

theorem batch_exists (pval : p = 2^32) (pos : 0 < n) (mp : 0 < m) (room : n ≤ 2^m)
    (width : t = 16*m) (size : d = 512*t)
    (many : Q = p^t) (side : s = p^(d/2)) :
    ∃ B : Batch Q s n, B.cost * n ≤ Q*s*s*(n+3) := by
  let alpha := Schedule.fin p
  have np : 0 < p := by rw [pval]; decide
  have hd : alpha.entries.Nodup := List.nodup_finRange _
  have ap : alpha.size = p := Schedule.size_fin _
  have pq : 0 < Q := by rw [many]; exact Nat.pow_pos np
  have ps : 0 < s := by rw [side]; exact Nat.pow_pos np
  obtain ⟨ss,C,len,distinct,sep,half,h,_⟩ :=
    digit_panels.{0,0,0} alpha hd (ap.trans pval) mp width size
  let B : Batch Q s n :=
    ⟨p,alpha,⟨0,np⟩,hd,t,d,ss,C,distinct,sep,half,by rw [len]; exact room,
      by rw [ap,many],by rw [ap,side],pq,ps,pos⟩
  refine ⟨B,reduce_fraction pos (Nat.le_trans room
    (Nat.pow_le_pow_right (by decide) (show m ≤ t by omega))) ?_⟩
  have dims : Q*s*s = alpha.size^t * alpha.size^d := by
    rw [ap,many,side,Nat.mul_assoc,← Nat.pow_add, show d/2+d/2 = d by omega]
  rw [dims]
  exact h

theorem batch_fit (pval : p = 2^32) (base : 2 ≤ n.log2)
    (mval : m = n.log2+1) (width : t = 16*m) (size : d = 512*t)
    (many : Q = p^t) (side : s = p^(d/2)) :
    Q*s*n ≤ n^262144 := by
  have low : 2^n.log2 ≤ n := Nat.log2_self_le (by intro e; simp [e] at base)
  have high : n ≤ 2^m := mval.symm ▸ Nat.le_of_lt Nat.lt_log2_self
  calc
    Q*s*n ≤ Q*s*2^m := Nat.mul_le_mul_left _ high
    _ = 2^(32*t + 32*(d/2) + m) := by
      rw [many,side,pval,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
    _ ≤ 2^(n.log2 * 262144) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^n.log2)^262144 := Nat.pow_mul ..
    _ ≤ n^262144 := Nat.pow_le_pow_left low 262144

theorem plan_exists (ha : n^262144 ≤ a) (hb : n^262144 ≤ b) (hn : 0 < n) :
    ∃ P : Plan a b n, P.products*n ≤ a*b*(n+15) := by
  by_cases small : n < 4
  · refine ⟨.direct,?_⟩
    rw [Plan.products,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul (Nat.le_of_lt small) (Nat.le_of_lt small)
    omega
  have base : 2 ≤ n.log2 := Nat.le_of_not_lt (fun h =>
    small ((Nat.log2_lt (Nat.ne_of_gt hn)).mp h))
  let m := n.log2+1
  let t := 16*m
  let d := 512*t
  let p := 2^32
  let Q := p^t
  let s := p^(d/2)
  have room : n ≤ 2^m := Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨B,budget⟩ := batch_exists (p := p) (s := s) (Q := Q) (d := d) (t := t)
    rfl hn (Nat.succ_pos _) room rfl rfl rfl rfl
  have fit : Q*s*n ≤ n^262144 := batch_fit (n := n) (p := p) (m := m) (d := d) (t := t)
    rfl base rfl rfl rfl rfl rfl
  have sub : s*n ≤ Q*s*n := by
    rw [Nat.mul_assoc]
    simpa using Nat.mul_le_mul_right (s*n) B.pq
  exact ⟨.tiled B,tiled_bound B (Nat.le_trans fit ha) (Nat.le_trans sub (Nat.le_trans fit hb)) budget⟩

/-- At most ab(1+15/n) products. The same plan works for all biadditive maps. -/
theorem thin_biadditive (ha : n^262144 ≤ a) (hb : n^262144 ≤ b) (hn : 0 < n) :
    ∃ P : Plan a b n, P.products*n ≤ a*b*(n+15) ∧
      ∀ {U : Type u} {V : Type v} {W : Type w} [IntModule U] [IntModule V] [IntModule W]
        (μ : Biadditive U V W) (X : Fin a → Fin b → U) (Y : Fin b → Fin n → V) i k,
        P.run μ X Y i k = total (List.finRange b) (fun j => μ.apply (X i j) (Y j k)) := by
  obtain ⟨P,h⟩ := plan_exists (a := a) (b := b) (n := n) ha hb hn
  exact ⟨P,h,fun {_ _ _} _ _ _ => P.run_correct⟩

theorem thin_rank {v : Nat} (ha : v^262144 ≤ a) (hb : v^262144 ≤ b) (hv : 0 < v) :
    ∃ P : Plan a b v, P.products * v ≤ a*b*(v+15) ∧
      ∀ {K : Type u} [CommRing K], P.Correct K := by
  obtain ⟨P,h⟩ := plan_exists (a := a) (b := b) (n := v) ha hb hv
  exact ⟨P,h,fun {K} _ => P.correct K⟩

end ThinMatmul.Panel
