import RamWireMachine

/-! Bound every encountered field and the accumulated bit-list
visits, including register comparisons and the clear-only case. -/
namespace ThinMatmul.WordRAM.Flat.Physical
variable {A B : Type} {b n : ℕ}

def Fits (b : ℕ) : Op → Prop
  | .idle => True
  | .kill key => key.length ≤ b
  | .load key x => key.length ≤ b ∧ x.length+1 ≤ b
  | .combine _ i j => i.length ≤ b ∧ j.length ≤ b

namespace Store

structure Well (s : Store) (b n : ℕ) : Prop where
  number : s.next.length ≤ n
  rows : s.stack.length ≤ n
  count : s.mem.length ≤ n
  operands : ∀ v ∈ s.stack, v.2.1.length ≤ b ∧ v.2.2.length ≤ b
  words : Small s.mem b
  used : s.cost ≤ 1024*(b+1)*n^2

variable {s : Store}

theorem Well.load (h : s.Well b n) {key : Bits} (fit : key.length ≤ b) :
    (s.read key).1.length ≤ b ∧ (s.read key).2 ≤ 136*(b+1)*(n+1) := by
  obtain ⟨x,y⟩ := fetch_ok h.words key [] (Nat.zero_le _)
  have z := y.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ h.count))
  refine ⟨x,?_⟩
  unfold read
  dsimp only
  nlinarith only [fit,z,Nat.le_mul_of_pos_right (b+1) (Nat.succ_pos n)]

theorem Well.emit_ok (h : s.Well b n) (room : n+1 ≤ b) (sign : Bool) (key : Bits)
    (fit : key.length ≤ b) (p : Bits × ℕ)
    (v : p.1.length ≤ b) (w : p.2 ≤ 136*(b+1)*(n+1)) :
    (s.emit sign key p).Well b (n+1) := by
  obtain ⟨fresh,used⟩ := h.load fit
  have num := h.number
  refine ⟨Nat.succ_le_succ num,Nat.succ_le_succ h.rows,Nat.succ_le_succ h.count,
    ?_,small_cons h.words fit ((Nat.succ_le_succ num).trans room),?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact ⟨fresh,v⟩
    · exact h.operands i m
  · unfold emit
    dsimp only
    nlinarith only [h.used,used,w,fit,fresh,v,num.trans (Nat.le_of_succ_le room),
      Nat.zero_le b,Nat.zero_le ((b+1)*n)]

theorem Well.run_ok (h : s.Well b n) (room : n+1 ≤ b) (i : Op) (fit : Fits b i) :
    (s.run i).Well b (n+1) := by
  have cheap : s.cost+8*(b+1) ≤ 1024*(b+1)*(n+1)^2 := by
    nlinarith only [h.used,Nat.zero_le b,Nat.zero_le ((b+1)*n)]
  cases i with
  | idle =>
    exact ⟨h.number.trans (Nat.le_succ _),h.rows.trans (Nat.le_succ _),
      h.count.trans (Nat.le_succ _),h.operands,h.words,
      (by change s.cost+4 ≤ _;omega)⟩
  | kill k =>
    change k.length ≤ b at fit
    exact ⟨h.number.trans (Nat.le_succ _),h.rows.trans (Nat.le_succ _),
      Nat.succ_le_succ h.count,h.operands,small_cons h.words fit (Nat.zero_le _),
      (by change s.cost+8*(k.length+1) ≤ _;omega)⟩
  | load i p => exact h.emit_ok room false i fit.1 (false::p,0) fit.2 (Nat.zero_le _)
  | combine sign i j =>
    obtain ⟨fitI,fitJ⟩ := fit
    exact h.emit_ok room sign i fitI _ (h.load fitJ).1 (h.load fitJ).2

theorem Well.all (l : List Op) (h : s.Well b n)
    (room : n+l.length ≤ b) (fit : ∀ i ∈ l, Fits b i) :
    (l.foldl run s).Well b (n+l.length) := by
  induction l generalizing n s with
  | nil => exact h
  | cons i l ih =>
    rw [List.length_cons] at room
    rw [List.foldl_cons,List.length_cons,show n+(l.length+1)=n+1+l.length by omega]
    exact ih (h.run_ok (by omega) i (fit i List.mem_cons_self)) (by omega)
      (fun j m => fit j (List.mem_cons_of_mem _ m))

theorem initial_well (b : ℕ) : empty.Well b 0 :=
  ⟨le_rfl,le_rfl,le_rfl,by simp [empty],by simp [Small,empty],Nat.zero_le _⟩

end Store

theorem commands_fit (p : Move) (h : p.height < b) : Fits b (command p) := by
  cases p <;> simp only [Move.height,command,Fits,num_size] at * <;> omega

theorem execute_bound (u : Port A) (L : Listing A B) (bounded : L.Bounded b)
    (width : u.width+1 ≤ b) (size : L.size ≤ b) :
    (execute u L).Well b (L.inputs.length+L.body.length) := by
  have len : 0+(instructions u L).length = L.inputs.length+L.body.length := by
    simp [instructions]
  rw [←len]
  apply (Store.initial_well b).all
  · rw [len]
    exact (Nat.le_add_right _ L.taps.length).trans size
  intro i hi
  rcases List.mem_append.mp hi with p|p
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp p
    exact ⟨by rw [num_size];exact (bounded.1 x hx).le,(Nat.succ_le_succ (u.fit x.1)).trans width⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp p
    exact commands_fit x (bounded.2.1 x hx)

end ThinMatmul.WordRAM.Flat.Physical
