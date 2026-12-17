import ThinMatmul.PopulationResources

/-!
A ledger for the actual integer resources. Each job is executed
twice. Copies are updated sequentially. A reader-side job touches
each of the two side dots once. A held-side job touches the width
dot twice. In particular every floor uses its actual input.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic ThinMatmul.MultiState
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n k d : Nat} {J : Job} {L : Log K} {R B : K} {u : Dots}

structure Funded (L : Log K) (u : Dots) (B : K) : Prop where
  copies_pos : 0 < u.copies
  side_pos : 0 < u.side
  width_pos : 0 < u.width
  copies : B ≤ L.ln (u.copies:K)
  side : B ≤ L.ln (u.side:K)
  width : B ≤ L.ln (u.width:K)

def value (L : Log K) (u : Dots) := L.ln (u.copies:K)+2*L.ln (u.side:K)
def sideGain (L : Log K) (J : Job) :=
  if J.reads then 2*earned L J.move J.early J.size else 0
def widthGain (L : Log K) (J : Job) :=
  if J.reads then 0 else 2*earned L J.move J.early J.size
def charge (L : Log K) (n k d : Nat) (R : K) (J : Job) :=
  2*cost L n k d R (frac K J.move)

omit [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Funded.mono (h : Funded L u B) {b : K} (hb : b ≤ B) : Funded L u b :=
  ⟨h.copies_pos,h.side_pos,h.width_pos,Std.le_trans hb h.copies,
    Std.le_trans hb h.side,Std.le_trans hb h.width⟩

def Changes (L : Log K) (n k d : Nat) (R B : K) (u : Dots) (J : Job) : Prop :=
  let v := u.doPair J n k
  Funded L v B ∧ v.copies ≤ u.copies ∧
    0 ≤ value L u + sideGain L J - value L v ∧
    value L u + sideGain L J - value L v ≤ 2*slotSlack L n d ∧
    L.ln (u.width:K) + widthGain L J ≤ L.ln (v.width:K) + charge L n k d R J

theorem reader_change (ok : Good L d R J) (h : Limits n k d) (hr : J.reads = true)
    (hb : reserve L n d R ≤ B) (hu : Funded L u (B+charge L n k d R J)) :
    Changes L n k d R B u J := by
  have z := ok.cost_nonneg h
  have e := earned_nonneg L ok.valid J.early J.size
  obtain ⟨a,b,c,i,j,w⟩ := hu
  unfold charge at i j w
  obtain ⟨ic,vd⟩ := ok.fits h a b (by grind) (by grind)
  obtain ⟨a',b',le,i',j'⟩ := ok.update h ic vd
  have loss := job_dimension L h ok.valid ok.size ic vd
  have ic' := (ok.fits h a' b (by grind) (by grind)).1
  obtain ⟨a'',_,le',i'',_⟩ := ok.update h ic' vd
  have loss' := job_dimension L h ok.valid ok.size ic' vd
  simp only [Job.loss,hr,ite_true] at loss loss'
  simp only [Changes,Dots.doPair,hr,ite_true,value,sideGain,widthGain,charge]
  refine ⟨⟨a'',b',c,by grind,by grind,by grind⟩,Nat.le_trans le' le,?_⟩
  grind

theorem held_change (ok : Good L d R J) (h : Limits n k d) (hr : J.reads = false)
    (hb : reserve L n d R ≤ B) (hu : Funded L u (B+charge L n k d R J)) :
    Changes L n k d R B u J := by
  have z := ok.cost_nonneg h
  have e := earned_nonneg L ok.valid J.early J.size
  obtain ⟨a,b,c,i,j,w⟩ := hu
  unfold charge at i j w
  obtain ⟨ic,vd⟩ := ok.fits h a c (by grind) (by grind)
  obtain ⟨a',c',le,i',w'⟩ := ok.update h ic vd
  have loss := job_dimension L h ok.valid ok.size ic vd
  obtain ⟨ic',vd'⟩ := ok.fits h a' c' (by grind) (by grind)
  obtain ⟨a'',c'',le',i'',w''⟩ := ok.update h ic' vd'
  have loss' := job_dimension L h ok.valid ok.size ic' vd'
  simp only [Job.loss,hr,Bool.false_eq_true,ite_false] at loss loss'
  simp only [Changes,Dots.doPair,hr,Bool.false_eq_true,ite_false,value,sideGain,widthGain,charge]
  refine ⟨⟨a'',b,c'',by grind,by grind,by grind⟩,Nat.le_trans le' le,?_⟩
  grind

theorem change (ok : Good L d R J) (h : Limits n k d) (hb : reserve L n d R ≤ B)
    (hu : Funded L u (B+charge L n k d R J)) : Changes L n k d R B u J := by
  cases e : J.reads
  · exact held_change ok h e hb hu
  · exact reader_change ok h e hb hu

def sumOn (f : Job → K) (l : List Job) := (l.map f).sum

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumOn_append (f : Job → K) (l r : List Job) :
    sumOn f (l++r) = sumOn f l + sumOn f r := by
  induction l with
  | nil => simp only [sumOn,List.nil_append,List.map_nil,List.sum_nil]; grind
  | cons a l ih =>
    simp only [sumOn,List.cons_append,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind

theorem ledger (L : Log K) (h : Limits n k d) (l : List Job)
    (good : ∀ J ∈ l, Good L d R J) (hb : reserve L n d R ≤ B)
    (hu : Funded L u (B+sumOn (charge L n k d R) l)) :
    let v := u.doAll l n k
    Funded L v B ∧ v.copies ≤ u.copies ∧
      0 ≤ value L u + sumOn (sideGain L) l - value L v ∧
      value L u + sumOn (sideGain L) l - value L v ≤ (l.length:K)*(2*slotSlack L n d) ∧
      L.ln (u.width:K) + sumOn (widthGain L) l ≤
        L.ln (v.width:K) + sumOn (charge L n k d R) l := by
  induction l generalizing B with
  | nil =>
    simp only [sumOn,List.map_nil,List.sum_nil,Dots.doAll_nil,List.length_nil] at *
    rw [Semiring.natCast_zero]
    refine ⟨hu.mono (by grind),Nat.le_refl _,?_⟩
    grind
  | cons J l ih =>
    have ok := good J (by simp)
    have hz : 0 ≤ charge L n k d R J := by
      have := ok.cost_nonneg h
      unfold charge
      grind
    have hq : Funded L u (B+charge L n k d R J+sumOn (charge L n k d R) l) := by
      rw [Semiring.add_assoc]
      exact hu
    obtain ⟨hf,hc,hlo,hhi,hw⟩ := ih (fun x hx => good x (by simp [hx])) (by grind) hq
    obtain ⟨hf',hc',hlo',hhi',hw'⟩ := change ok h hb hf
    simp only [Dots.doAll_cons,List.length_cons,Semiring.natCast_succ,Semiring.right_distrib,
      Semiring.one_mul]
    refine ⟨hf',Nat.le_trans hc' hc,?_⟩
    simp only [sumOn,List.map_cons,List.sum_cons] at *
    grind

end ThinMatmul.Population
