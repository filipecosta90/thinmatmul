import RamWireStream

/-! The physical bit budget may be computed entirely from the
observed fields. Its proof of validity needs no circuit semantics. -/
namespace ThinMatmul.WordRAM.Flat.Physical

variable {A B X : Type} {b : ℕ}

def high (f : X → ℕ) : List X → ℕ
  | [] => 0
  | x::l => max (f x + 1) (high f l)

theorem high_iff (f : X → ℕ) (l : List X) : high f l ≤ b ↔ ∀ i ∈ l, f i < b := by
  induction l with
  | nil => simp [high]
  | cons x l ih => simp only [high,max_le_iff,ih,List.mem_cons];simp

variable (u : Port A) (v : Port B) (L : Listing A B)

def width := max L.size
  (max (max (high Prod.snd L.inputs) (max (high Move.height L.body) (high Prod.snd L.taps)))
    (max (max (u.width+1) (v.width+1)) (max u.price v.price)))

theorem width_iff : width u v L ≤ b ↔ Room u v L b := by
  simp only [width,max_le_iff,high_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.length,h.addresses,h.labels,h.fees⟩⟩

def cap := 256*(width u v L+1)^2

theorem probe_le [DecidableEq B] (x : B) :
    ((parsed u v L).query u v x).2 ≤ cap u v L := by
  rw [parsed_eq]
  exact ((width_iff u v L).mp le_rfl).query_bound x

theorem cap_le (h : Room u v L b) : cap u v L ≤ 256*(b+1)^2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ ((width_iff u v L).mpr h)) 2)

/-- Resolve a row in a list by its unary ordinal. Skipping a record
charges for the whole key, even when only traversing its field. -/
def seek : Bits → List Cell → Bits × ℕ
  | _,[] => ([],2)
  | [],x::_ => (x.1,8*(x.1.length+x.2.length+1))
  | _::i,x::l =>
    let z := seek i l
    (z.1,8*(x.1.length+x.2.length+1)+z.2)

theorem seek_ok (l : List Cell) (i : Fin l.length) :
    (seek (num i.val) l).1 = (l.get i).1 := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    rcases i with ⟨_|j,h⟩
    · rfl
    · exact ih ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem seek_le (l : List Cell) (i : Bits) (h : Small l b) :
    (seek i l).2 ≤ 16*(b+1)*(l.length+1) := by
  induction l generalizing i with
  | nil => simp [seek];omega
  | cons x l ih =>
    obtain ⟨f,g⟩ := h x List.mem_cons_self
    rw [List.length_cons,mul_add (16*(b+1)) (l.length+1),mul_one]
    cases i with
    | nil => simp only [seek];omega
    | cons c i =>
      have := ih i (fun _ hl => h _ (List.mem_cons_of_mem _ hl))
      simp only [seek]
      omega

def keysTape (l : List A) := Stream.cells.emit (l.map (fun x => (u.put x,[])))

def decodeKeys (l : Bits) := Stream.cells.readMany l.length l

theorem decode_keys (l : List A) :
    decodeKeys (keysTape u l) =
      (l.map (fun x => (u.put x,[])),[],(keysTape u l).length) := by
  simpa only [List.append_nil,decodeKeys,keysTape] using Stream.cells.cancel_many
    (l.map (fun x => (u.put x,[]))) [] _ le_rfl

def keyTime (l : List A) :=
  (l.map u.write).sum + 64*((keysTape u l).length + (decodeKeys (keysTape u l)).2.2)

def inspectKey (l : List A) (i : Fin l.length) :=
  let rows := (decodeKeys (keysTape u l)).1
  let x := seek (num i.val) rows
  ((u.get x.1).map Prod.fst,4*(i.val+1)+x.2+u.read x.1)

theorem at_key (l : List A) (i : Fin l.length) :
    (seek (num i.val) (decodeKeys (keysTape u l)).1).1 = u.put (l.get i) := by
  let f := fun x => (u.put x,([] : Bits))
  rw [decode_keys]
  have h := seek_ok (l.map f) ⟨i.val,by rw [List.length_map];exact i.isLt⟩
  exact h.trans (by simp [f,List.get_eq_getElem])

theorem key_eq (l : List A) (i : Fin l.length) :
    (inspectKey u l i).1 = some (l.get i) := by
  simp only [inspectKey,at_key,u.get_put,Option.map_some]

theorem key_bounds (l : List A) (size : l.length ≤ b) (fit : u.width ≤ b)
    (fee : u.price ≤ b) :
    keyTime u l ≤ 4096*(b+1)^3 ∧
      ∀ i, (inspectKey u l i).2 ≤ 256*(b+1)^2 := by
  have lim := Stream.cells.upper (l.map (fun x => (u.put x,[]))) (2*b+2) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    have := (u.fit y).trans fit
    simp only [Stream.cells,Stream.pair,List.length_append,Stream.field_size,List.length_nil]
    omega)
  rw [List.length_map] at lim
  have m : (keysTape u l).length ≤ b*(2*b+2+1)+1 :=
    lim.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ size))
  have w := (sumBound l u.write b (fun i _ => (u.write_le i).trans fee)).trans
    (Nat.mul_le_mul_right _ size)
  constructor
  · simp only [keyTime,decode_keys]
    nlinarith only [m,w,Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]
  intro i
  have sm : Small (decodeKeys (keysTape u l)).1 b := by
    rw [decode_keys]
    intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨(u.fit x).trans fit,Nat.zero_le _⟩
  have s := seek_le _ (num i.val) sm
  have len : (decodeKeys (keysTape u l)).1.length ≤ b := by
    simp only [decode_keys,List.length_map];exact size
  have short := s.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))
  have h := (u.read_le (l.get i) []).trans fee
  rw [List.append_nil] at h
  simp only [inspectKey,at_key]
  nlinarith only [short,h,i.isLt.trans_le size,Nat.zero_le b,Nat.zero_le (b^2)]

end ThinMatmul.WordRAM.Flat.Physical
