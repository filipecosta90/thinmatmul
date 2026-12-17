import HistoryMaskWord
/-! The products of denominators and all unreduced numerators are
controlled here. The accumulator for the denominator grows linearly in the
number of columns, giving a quadratic bound on expression size even if
shared subexpressions are charged on each visit. -/
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask.Word
open PackedHistory (Term Batch)
variable {K : ℕ} {B : Word} {l : List (Word × Word)}

def pair (p : Word × Word) : Term := (p.1.val,p.2.val)

def aggregate : List (Word × Word) → Word × Word
  | [] => (put 1,put 0)
  | (t,u)::ts =>
    let v := aggregate ts
    (times t v.1,plus (times (times (put 2) u) v.1) (times t v.2))

theorem aggregate_val (l : List (Word × Word)) :
    pair (aggregate l) = PackedHistory.aggregate (l.map pair) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨t,u⟩ := x
    simp only [List.map_cons,show pair (t,u) = (t.val,u.val) from rfl,
      PackedHistory.aggregate,← ih]
    rfl

def localMark (B : Word) (l : List (Word × Word)) :=
  let v := aggregate l
  rem (quot v.2 (times B v.1)) (times (put 8) (power B 4))

theorem localMark_val (B : ℕ) (l : List (Word × Word)) :
    (localMark (put B) l).val =
      PackedHistory.localLeg B (l.map pair) % PackedDigit.Sum.modulus B := by
  simp only [localMark,quot,rem,times,power_val,PackedHistory.localLeg,← aggregate_val,
    PackedDigit.Sum.modulus,pair,put,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def Safe (K : ℕ) (l : List (Word × Word)) :=
  ∀ p ∈ l, p.1.size ≤ K ∧ p.2.size ≤ K

theorem aggregate_size (h : Safe K l) :
    (aggregate l).1.size ≤ (K+1)*l.length+1 ∧
    (aggregate l).2.size ≤ 4*(K+1)*(l.length+1)^2 := by
  induction l with
  | nil =>
    change 1 ≤ (K+1)*0+1 ∧ 1 ≤ 4*(K+1)*(0+1)^2
    simp;omega
  | cons p l ih =>
    obtain ⟨t,u⟩ := p
    obtain ⟨a,b⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have ht : t.size ≤ K := (h _ List.mem_cons_self).1
    have hu : u.size ≤ K := (h _ List.mem_cons_self).2
    simp only [aggregate,times,plus,show (put 2).size=2 from rfl,List.length_cons]
    constructor
    · nlinarith only [ht,a]
    · nlinarith only [ht,hu,a,b,Nat.zero_le K,Nat.zero_le l.length,Nat.zero_le (K*l.length)]

theorem localMark_size (hb : B.size ≤ K) (h : Safe K l) :
    (localMark B l).size ≤ 20*(K+1)*(l.length+1)^2 := by
  obtain ⟨a,b⟩ := aggregate_size h
  simp only [localMark,quot,rem,times,power_size,show (put 8).size=4 from rfl]
  nlinarith only [a,b,hb,Nat.zero_le K,Nat.zero_le l.length,Nat.zero_le (K*l.length),
    Nat.zero_le (l.length^2),Nat.zero_le (K*l.length^2)]

/-- Four types of input data: the public denominator T, the local slot
coordinate u, the higher packed digits k and the proposed digit h. -/
structure Inputs where
  T : Word
  u : Word
  k : Word
  h : Word

def bounded (K : ℕ) (x : Inputs) := x.T.size ≤ K ∧ x.u.size ≤ K ∧ x.k.size ≤ K ∧ x.h.size ≤ K

def term (B : Word) (a : Fin 3) (b : Batch) (x : Inputs) : Word × Word :=
  (x.T,if a = b.held then held B x.T x.u else
    if a = b.left then readerY B x.T x.u x.k x.h else readerZ B x.u x.h)

def encoded (B : Word) (a : Fin 3) (b : Batch) (v : List Inputs) :=
  localMark B (v.map (term B a b))

theorem encoded_size (hb : B.size ≤ K) (a : Fin 3) (b : Batch) (v : List Inputs)
    (h : ∀ x ∈ v, bounded K x) :
    (encoded B a b v).size ≤ 20*(64*(K+1)+1)*(v.length+1)^2 := by
  unfold encoded
  have he : Safe (64*(K+1)) (v.map (term B a b)) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,u,k,d⟩ := h x hx
    refine ⟨t.trans (by omega),?_⟩
    simp only [term]
    split
    · exact held_size hb t u
    · split
      · exact y_size hb t u k d
      · exact z_size hb u d
  simpa only [List.length_map] using localMark_size (B:=B) (by omega) he

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask.Word
