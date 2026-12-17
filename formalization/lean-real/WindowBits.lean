import WindowRecipe

/-! Self-delimiting binary format for the actually tabulated entries. -/
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
namespace Bits

abbrev Word := List Bool
structure Codec (A : Type) where
  send : A → Word
  get : Word → A × Word

variable {A B : Type}

def Codec.Exact (c : Codec A) (a : A) :=
  ∀ w, c.get (c.send a ++ w) = (a,w)

def Codec.pair (c : Codec A) (d : Codec B) : Codec (A × B) where
  send z := c.send z.1 ++ d.send z.2
  get w :=
    let a := c.get w
    let b := d.get a.2
    ((a.1,b.1),b.2)

theorem Codec.Exact.pair {c : Codec A} {d : Codec B} {x : A} {y : B}
    (h : c.Exact x) (g : d.Exact y) : (c.pair d).Exact (x,y) := by
  intro w
  simp only [Codec.pair,List.append_assoc,h _,g _]

def Codec.readList (c : Codec A) : ℕ → Word → List A × Word
  | 0,w => ([],w)
  | _,[] => ([],[])
  | _+1,false::w => ([],w)
  | t+1,true::w =>
    let a := c.get w
    let b := c.readList t a.2
    (a.1::b.1,b.2)

def Codec.many (c : Codec A) : Codec (List A) where
  send l := l.flatMap (fun x => true::c.send x) ++ [false]
  get w := c.readList w.length w

theorem Codec.read_exact (c : Codec A) {l : List A} (h : ∀ a ∈ l, c.Exact a) (w : Word)
    (t : ℕ) (le : l.length < t) : c.readList t (c.many.send l ++ w) = (l,w) := by
  induction l generalizing t with
  | nil => cases t with
    | zero => simp at le
    | succ t => rfl
  | cons a l ih =>
    cases t with
    | zero => simp at le
    | succ t =>
      have eq : c.many.send (a::l) ++ w = true :: (c.send a ++ (c.many.send l ++ w)) := by
        simp [Codec.many]
      rw [eq,Codec.readList,h a List.mem_cons_self]
      exact congrArg (fun z => (a::z.1,z.2)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        t (Nat.lt_of_succ_lt_succ le))

theorem Codec.size (c : Codec A) (l : List A) (k : ℕ) (h : ∀ a ∈ l, (c.send a).length ≤ k) :
    l.length < (c.many.send l).length ∧ (c.many.send l).length ≤ l.length*(k+1)+1 := by
  induction l with
  | nil => simp [many]
  | cons a l ih =>
    have e := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have f := h a List.mem_cons_self
    simp only [many,List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul] at *
    omega

theorem Codec.exactMany (c : Codec A) {l : List A} (h : ∀ a ∈ l, c.Exact a) :
    c.many.Exact l := by
  intro w
  apply c.read_exact h
  rw [List.length_append]
  exact Nat.lt_add_right _ (c.size l ((l.map (fun x => (c.send x).length)).sum)
    (by
      intro x hx
      clear h
      induction l with
      | nil => simp at hx
      | cons a l ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp hx with e|h
        · subst x;exact Nat.le_add_right ..
        · exact (ih h).trans (Nat.le_add_left ..))).1

def unary : Codec ℕ where
  send n := List.replicate n true ++ [false]
  get w := ((w.takeWhile id).length, w.drop ((w.takeWhile id).length+1))

theorem unary_ok (n : ℕ) : unary.Exact n := by
  intro w
  have h : (List.replicate n true ++ false::w).takeWhile id = List.replicate n true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  simp only [unary,List.append_assoc,List.singleton_append,h,List.length_replicate]
  have e : (List.replicate n true ++ false::w).drop (n+1) = w := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,List.drop_succ_cons,ih]
  rw [e]

def natural : ℕ → Codec ℕ
  | 0 => ⟨fun _ => [],fun w => (0,w)⟩
  | t+1 => ⟨fun n => decide (n%2=1)::(natural t).send (n/2),
      fun w => match w with
        | [] => (0,[])
        | b::w =>
          let a := (natural t).get w
          (a.1*2+b.toNat,a.2)⟩

theorem natural_size (n t : ℕ) : ((natural t).send n).length = t := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ (ih _)

theorem natural_ok {n t : ℕ} (h : n < 2^t) : (natural t).Exact n := by
  intro w
  induction t generalizing n with
  | zero =>
    have : n=0 := by simpa using h
    subst n; rfl
  | succ t ih =>
    rw [pow_succ] at h
    have a : n/2 < 2^t := by omega
    simp only [natural,List.cons_append,ih a]
    by_cases e : n%2=1 <;> simp [e] <;> omega

def signed (b : ℕ) : Codec ℤ where
  send z := decide (z<0) :: (natural (b+1)).send z.natAbs
  get w := match w with
    | [] => (0,[])
    | a::w =>
      let u := (natural (b+1)).get w
      (if a then -(u.1 : ℤ) else u.1,u.2)

theorem signed_size (z : ℤ) (b : ℕ) : ((signed b).send z).length = b+2 :=
  congrArg Nat.succ (natural_size _ _)

theorem signed_ok {z : ℤ} {b : ℕ} (h : z.natAbs ≤ 2^b) : (signed b).Exact z := by
  intro w
  have a : z.natAbs < 2^(b+1) := by rw [pow_succ];have := Nat.two_pow_pos b;omega
  simp only [signed,List.cons_append,natural_ok a _,decide_eq_true_eq]
  split
  next g => simp [abs_of_neg g]
  next g => simp [abs_of_nonneg (le_of_not_gt g)]

end Bits
end ThinMatmul.IntegralAlgebra.Recover
