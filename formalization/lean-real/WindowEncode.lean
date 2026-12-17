import WindowBitReceipt

/-! A partial decoder allows zero-width arrays. On a valid encoding
it always succeeds, consuming exactly one object and returning the
unused suffix. The bound on the number of emitted bits is uniform. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
namespace ThinMatmul.BudgetTransfer.Flat.Writing
open IntegralAlgebra.Recover.Bits (Word signed signed_ok signed_size natural natural_ok natural_size)

structure Writer (A : Type) (fee : ℕ) where
  emit : A → Word
  take : Word → Option (A × Word)

variable {A B : Type} {f g M n : ℕ}

namespace Writer

def Good (p : Writer A f) (x : A) : Prop :=
  (p.emit x).length ≤ f ∧ ∀ w, p.take (p.emit x ++ w) = some (x,w)

def via (p : Writer A f) (pack : B → A) (restore : A → Option B) : Writer B f where
  emit x := p.emit (pack x)
  take w := do
    let (a,v) ← p.take w
    let b ← restore a
    return (b,v)

theorem via_ok (p : Writer A f) (pack : B → A) (restore : A → Option B) (x : B)
    (h : p.Good (pack x)) (e : restore (pack x) = some x) : (p.via pack restore).Good x := by
  refine ⟨h.1,fun w => ?_⟩
  simp [via,h.2,e]

def pair (p : Writer A f) (q : Writer B g) : Writer (A × B) (f+g) where
  emit z := p.emit z.1 ++ q.emit z.2
  take w := do
    let (a,u) ← p.take w
    let (b,v) ← q.take u
    return ((a,b),v)

theorem pair_ok {p : Writer A f} {q : Writer B g} {x : A} {y : B}
    (a : p.Good x) (b : q.Good y) : (p.pair q).Good (x,y) := by
  refine ⟨?_,fun w => ?_⟩
  · simpa only [pair,List.length_append] using Nat.add_le_add a.1 b.1
  simp [pair,List.append_assoc,a.2,b.2]

def dependent {T : A → Type} (p : Writer A f) (q : ∀ a, Writer (T a) g) :
    Writer (Σ a, T a) (f+g) where
  emit z := p.emit z.1 ++ (q z.1).emit z.2
  take w := do
    let (a,u) ← p.take w
    let (b,v) ← (q a).take u
    return (⟨a,b⟩,v)

theorem dependent_ok {T : A → Type} {p : Writer A f} {q : ∀ a, Writer (T a) g}
    {x : A} {y : T x} (a : p.Good x) (b : (q x).Good y) :
    (p.dependent q).Good ⟨x,y⟩ := by
  refine ⟨?_,fun w => ?_⟩
  · simpa only [dependent,List.length_append] using Nat.add_le_add a.1 b.1
  simp [dependent,List.append_assoc,a.2,b.2]

def optional (p : Writer A f) : Writer (Option A) (f+1) where
  emit x := match x with | none => [false] | some a => true :: p.emit a
  take w := match w with
    | [] => none
    | false::u => some (none,u)
    | true::u => do
      let (a,v) ← p.take u
      return (some a,v)

theorem optional_ok {p : Writer A f} (x : Option A) (h : ∀ i, x = some i → p.Good i) :
    p.optional.Good x := by
  cases x with
  | none => simp [Good,optional]
  | some a => simp [Good,optional,(h a rfl).1,(h a rfl).2]

def receive (p : Writer A f) : ℕ → Word → Option (List A × Word)
  | 0,_ => none
  | _,[] => none
  | _+1,false::w => some ([],w)
  | t+1,true::w => do
    let (a,u) ← p.take w
    let (l,v) ← p.receive t u
    return (a::l,v)

def repeatFee (M f : ℕ) := M*(f+1)+1

def many (p : Writer A f) (M : ℕ) : Writer (List A) (repeatFee M f) where
  emit l := l.flatMap (fun a => true::p.emit a) ++ [false]
  take w := p.receive (M+1) w

theorem many_ok (p : Writer A f) (l : List A) (size : l.length ≤ M)
    (h : ∀ a ∈ l, p.Good a) : (p.many M).Good l := by
  induction l generalizing M with
  | nil => exact ⟨by simp [many,repeatFee],fun _ => rfl⟩
  | cons a l ih =>
    cases M with
    | zero => simp at size
    | succ m =>
      have ha := h _ List.mem_cons_self
      have hb := ih (Nat.le_of_succ_le_succ size) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      refine ⟨?_,fun w => ?_⟩
      · have h1 := ha.1
        have h2 := hb.1
        simp only [many,repeatFee,List.length_append,List.flatMap_cons,List.length_cons,
          Nat.succ_mul,List.length_nil] at h2 ⊢
        omega
      · have eq : (p.many (m+1)).emit (a::l) ++ w = true::p.emit a ++ ((p.many m).emit l ++ w) := by
          simp [many]
        rw [eq]
        have e : p.receive (m+1) ((p.many m).emit l ++ w) = _ := hb.2 w
        change p.receive (m+1+1) _ = _
        rw [List.cons_append,receive,ha.2]
        simp [e]

def tabular (p : Writer A f) (n M : ℕ) : Writer (Table n A) (repeatFee M f) :=
  (p.many M).via Table.entries (fun l => if h : l.length = n then some ⟨l,h⟩ else none)

theorem table_ok (p : Writer A f) (a : Table n A) (h : n ≤ M)
    (b : ∀ x ∈ a.entries, p.Good x) : (p.tabular n M).Good a := by
  apply via_ok
  · exact many_ok p _ (a.len.le.trans h) b
  simp only [dite_eq_left a.len]

def width (M : ℕ) := M*M+M+3

def variableNat (M : ℕ) : Writer ℕ (width M) :=
  ⟨(natural (width M)).send,fun w => some ((natural (width M)).get w)⟩

theorem nat_ok (x : ℕ) (h : x ≤ M*M+M+2) :
    (variableNat M).Good x := by
  have e : x < 2^width M := h.trans_lt (Nat.lt_succ_self _ |>.trans_le Nat.lt_two_pow_self.le)
  exact ⟨(natural_size x (width M)).le,fun w => congrArg some (natural_ok e w)⟩

def bounded (n M : ℕ) : Writer (Fin n) (width M) :=
  (variableNat M).via Fin.val (fun x => if h : x < n then some ⟨x,h⟩ else none)

theorem bounded_ok (x : Fin n) (h : n ≤ M) : (bounded n M).Good x := by
  apply via_ok
  · exact nat_ok _ (x.isLt.le.trans (h.trans (by omega)))
  simp only [dite_eq_left x.isLt]

def integer (M : ℕ) : Writer ℤ (width M) :=
  ⟨(signed (M*M+M)).send,fun w => some ((signed (M*M+M)).get w)⟩

theorem integer_ok (x : ℤ) (h : x.natAbs ≤ 2^(M*M+M)) :
    (integer M).Good x :=
  ⟨(signed_size _ _).trans_le (Nat.le_succ _),fun w => congrArg some (signed_ok h w)⟩

def flag : Writer Bool 1 where
  emit a := [a]
  take w := match w with | [] => none | a::v => some (a,v)

theorem flag_ok (a : Bool) : flag.Good a := ⟨le_rfl,fun _ => rfl⟩
end Writer
end ThinMatmul.BudgetTransfer.Flat.Writing
