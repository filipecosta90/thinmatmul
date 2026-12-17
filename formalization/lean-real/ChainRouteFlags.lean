import Adaptive
import ChainRouteTicket
import LiveWeave

/-! Exact address of every class bit after chronological packing.
Out-of-range roots and times read as false. -/
namespace ThinMatmul.LiveChart
open ReaderResidue (Digits Shape)
open BlockVariance (Move Tuple)
open LiveCap (Site Stamp)
open LiveCap.Inventory (Deck glyph stamps)
open PackedBranch (Job Dots Shapes)
open PackedHistory (execute)
open ReaderPolicy
open Cut
noncomputable section
variable {s n d m : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {p : Piece u F} {z : Adaptive}

def entryFlag (l : List Entry) (t : ℕ) : Bool :=
  (l[t]?.map (fun x => x.2.1)).getD false

private theorem converts (D : Digits n m) (i : Fin m) (x : D.Value i) :
    (D.convert i x).1 = x.1 := by
  have inj (a b c : Bool) (eq : ReaderSwap.grade a b = ReaderSwap.grade a c) : b = c := by
    cases a <;> cases b <;> cases c <;> first | rfl | contradiction
  exact inj (D.second i) _ _ (D.convert_grade i x)

private theorem flag_label (D : Digits n m) (x : D.Labels) (t : ℕ) :
    entryFlag (serial D.moves (D.toTuple x)) t = if h : t < m then (x ⟨t,h⟩).1 else false := by
  induction m generalizing t with
  | zero => simp [Digits.moves,serial,entryFlag]
  | succ m ih =>
    cases t with
    | zero => exact converts D 0 (x 0)
    | succ t =>
      change entryFlag (serial D.tail.moves (D.tail.toTuple (fun i => x i.succ))) t = _
      refine (ih D.tail (fun i => x i.succ) t).trans ?_
      split <;> split <;> first | rfl | omega

theorem raw_flag (D : Digits n m) (x : Tuple D.moves) (t : ℕ) :
    ((List.finRange m).any fun k => decide (k.val=t) && ((labels D).symm x k).fst) =
      entryFlag (serial D.moves x) t := by
  obtain ⟨y,rfl⟩ := (labels D).surjective x
  rw [Equiv.symm_apply_apply]
  change _ = entryFlag (serial D.moves (D.toTuple y)) t
  rw [flag_label,Bool.eq_iff_iff,List.any_eq_true]
  simp only [List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    constructor
    · rintro ⟨k,rfl,bit⟩; exact bit
    · intro e; exact ⟨⟨t,h⟩,rfl,e⟩
  · constructor
    · rintro ⟨k,rfl,_⟩; omega
    · intro e; contradiction

theorem rows_flag (D : Digits n m) (ps : List (Shape n))
    (x : Fin ps.length → Tuple D.moves) (t i : ℕ) :
    raw D ps (rowsOf D ps x) t i =
      if h : i < ps.length then entryFlag (serial D.moves (x ⟨i,h⟩)) t else false := by
  induction ps generalizing i with
  | nil => simp [raw]
  | cons p ps ih =>
    change raw D (p::ps) (combine D.moves (bundle D ps)
      (x 0,rowsOf D ps (fun j => x j.succ))) t i = _
    cases i with
    | zero =>
      simp only [raw,Equiv.symm_apply_apply]
      exact raw_flag D (x 0) t
    | succ i =>
      simp only [raw,Equiv.symm_apply_apply]
      rw [ih]
      by_cases e : i < ps.length
      · rw [dite_eq_left e,dite_eq_left (show i+1 < (p::ps).length from Nat.succ_lt_succ e)]; rfl
      · rw [dite_eq_right e,dite_eq_right (show ¬i+1 < (p::ps).length from mt Nat.lt_of_succ_lt_succ e)]

def deckFlag : (es : List Stamp) → Deck s es → ℕ → Fin s → Bool
  | [],_,_,_ => false
  | _::_,x,0,i => (x.1 i).1
  | _::es,x,t+1,i => deckFlag es x.2 t i

theorem pack_flag (es : List Stamp) (x : Deck s es) (t : ℕ) (i : Fin s) :
    entryFlag (serial (es.map glyph) (pack s es x i)) t = deckFlag es x t i := by
  induction es generalizing t with
  | nil => change entryFlag [] t = false; simp [entryFlag]
  | cons e es ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih x.2 t

def classes (es : List Stamp) (x : Deck s es) : Bits ℕ := fun t i =>
  if h : i < s then deckFlag es x t ⟨i,h⟩ else false

theorem grid_flag (p : Piece u F) (x : Deck s (stamps n p.1)) (t i : ℕ) :
    raw (D u p.1) p.2.ps (grid p x) t i = classes _ x t i := by
  let y := (Equiv.arrowCongr (finCongr p.2.length.symm)
    (castOrder (ordered_digits u p.1)).e) (pack s _ x)
  change raw _ _ (rowsOf _ _ y) t i = _
  rw [rows_flag,classes]
  split
  · rename_i h
    rw [dite_eq_left (h.trans_eq p.2.length)]
    change entryFlag (serial _ ((castOrder (ordered_digits u p.1)).e
      (pack s _ x ((finCongr p.2.length.symm).symm ⟨i,h⟩)))) _ = _
    rw [(castOrder _).list,pack_flag]
    rfl
  · split <;> first | rfl | have := p.2.length; omega

theorem Ticket.grid_fits (v : Ticket z p) (x : Deck s (stamps n p.1))
    (ok : ∀ t f, ideal v.reader v.ranks [] t = some f → ∀ i, f.reads 0 i →
      (classes _ x t i = true ↔ i ∈ (execute v.reader v.ranks)[t]?.getD [])) :
    v.Fits (grid p x) := by
  apply (branches_iff _ _ _ _ [] 0).mpr
  intro t f hit i read
  rw [Nat.zero_add,grid_flag]
  exact ok t f hit i read

end
end ThinMatmul.LiveChart
