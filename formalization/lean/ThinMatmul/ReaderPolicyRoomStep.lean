import ThinMatmul.ReaderPolicyRoom

/-!
# A visit with two possible outputs per move

Each reader reserves two positions on each move, of which at most
one can be active. The second move reads exactly when the first move
was held or exchanged. The guard is checked on the actual active
positions in the policy, including an exchange followed by a read.
-/
namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.Dyadic (Pair)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

variable (s : Setup l) (i : Cursor a l) (q : Word l)

def IdleAt (j : Nat) :=
  ∀ k : Fin a.m, k.val = j → s.source i k q = none

def ReadAt (j : Nat) (b : Bool) :=
  ∃ k : Fin a.m, k.val = j ∧ ∃ f, s.source i k q = some f ∧ (i.label q k).fst = b

def ActiveAt (j : Nat) (b : Bool) :=
  (s.ReadAt i q j b ∧ s.IdleAt i q (j+1)) ∨
  (s.IdleAt i q j ∧ s.ReadAt i q (j+1) b)

def HeldAt (j : Nat) := s.IdleAt i q j ∧ s.IdleAt i q (j+1)

def Visit (j : Nat) :=
  (s.ActiveAt i q j false ∧ s.HeldAt i q (j+2)) ∨
  ((s.HeldAt i q j ∨ s.ActiveAt i q j true) ∧ ∃ b, s.ActiveAt i q (j+2) b)

def Prescribed (j : Nat) (p : Pair) :=
  ∀ (k : Fin a.m), j ≤ k.val → k.val < j+4 →
    ∀ f, s.source i k q = some f → s.shift f i.index = p.h

def Guard (j : Nat) :=
  ∀ (k : Fin a.m), k.val = j → ∀ f, s.source i k q = some f →
    s.Room i k f (s.current i q j)

def Guards (j m : Nat) :=
  ∀ (k : Fin a.m), j ≤ k.val → k.val < j+m → ∀ f, s.source i k q = some f →
    s.Room i k f (s.current i q k.val)

theorem guard_two {j : Nat} (h : s.Guard i q j) (h' : s.Guard i q (j+1)) :
    s.Guards i q j 2 := by
  intro k lo hi f e
  by_cases eq : k.val = j
  · rw [eq]; exact h k eq f e
  · have eq' : k.val = j+1 := by omega
    rw [eq']; exact h' k eq' f e

theorem guard_append {j m r : Nat} (h : s.Guards i q j m)
    (h' : s.Guards i q (j+m) r) : s.Guards i q j (m+r) := by
  intro k lo hi
  by_cases lt : k.val < j+m
  · exact h k lo lt
  · exact h' k (by omega) (by omega)

theorem no_read {j : Nat} (idle : s.IdleAt i q j) :
    s.Guard i q j ∧ s.current i q (j+1) = s.current i q j := by
  constructor
  · intro k e f h
    rw [idle k e] at h; contradiction
  · by_cases lt : j < a.m
    · let k : Fin a.m := ⟨j, lt⟩
      change s.current i q (k.val+1) = _
      rw [s.advance]
      simp only [pick,test,idle k rfl,Option.bind_none,Option.elim_none]
      rfl
    · rw [current,dite_eq_right lt]

theorem held_move {j : Nat} (h : s.HeldAt i q j) :
    s.Guards i q j 2 ∧ s.current i q (j+2) = s.current i q j := by
  have r := s.no_read i q h.1
  have t := s.no_read i q h.2
  exact ⟨s.guard_two i q r.1 t.1,t.2.trans r.2⟩

structure Ready (p : Pair) : Prop where
  valid : p.Valid
  large : 4 ≤ N
  initial : cap (a.shape (i.label q)) ≤ N^92
  divides : (a.shape (i.label q)).d ∣ p.h
  ratio : (a.shape (i.label q)).L ≤ (2*N)*p.before

def CorrectMove (j : Nat) (p : Pair) (second : Bool) :=
  ∀ k : Fin a.m, j ≤ k.val → k.val < j+2 →
    a.D.n k + 1 = p.u ∧ a.D.second k = second ∧
      ∀ f, s.source i k q = some f → s.shift f i.index = p.h

def moved (p : Pair) (second b : Bool) :=
  if ReaderSwap.grows second b then p.after else p.before

private theorem chosen_length (p : Pair) (second b : Bool) (n : Nat) (hu : n+1=p.u) :
    childLength second b n * p.h = moved p second b := by
  unfold moved Pair.before Pair.after
  rw [← hu,Nat.add_sub_cancel]
  cases second <;> cases b <;> rfl

theorem at_read {j m : Nat} {p : Pair} {second b : Bool}
    (h : Ready i q p) (move : s.CorrectMove i q j p second)
    (lo : j ≤ m) (hi : m < j+2)
    (start : (s.current i q m).L = p.before) (read : s.ReadAt i q m b) :
    s.Guard i q m ∧ (s.current i q (m+1)).L = moved p second b := by
  obtain ⟨k,rfl,f,source,bit⟩ := read
  obtain ⟨hu,hs,shift⟩ := move k lo hi
  have he := shift f source
  have room := s.room_of_length i q k f h.large h.initial
    (he.symm ▸ h.valid.2) (by rw [he]; exact h.divides)
    (by rw [start,hu,he]; rfl) (by rw [start]; exact h.ratio)
  constructor
  · intro k' eq f' e
    have kk : k' = k := Fin.ext eq
    subst k'
    rw [source] at e
    exact Option.some.inj e ▸ room
  · rw [s.advance,s.live i k q f source room]
    change childLength (a.D.second k) (i.label q k).fst (a.D.n k) * s.shift f i.index = _
    rw [bit,hs,he]
    exact chosen_length p second b _ hu

theorem active_move {j : Nat} {p : Pair} {second b : Bool}
    (h : Ready i q p) (move : s.CorrectMove i q j p second)
    (start : (s.current i q j).L = p.before) (active : s.ActiveAt i q j b) :
    s.Guards i q j 2 ∧ (s.current i q (j+2)).L = moved p second b := by
  rcases active with ⟨r,idle⟩ | ⟨idle,r⟩
  · have g := s.at_read i q h move (Nat.le_refl _) (by omega) start r
    have d := s.no_read i q idle
    exact ⟨s.guard_two i q g.1 d.1,(congrArg Shape.L d.2).trans g.2⟩
  · have d := s.no_read i q idle
    have g := s.at_read i q h move (by omega) (by omega)
      ((congrArg Shape.L d.2).trans start) r
    exact ⟨s.guard_two i q d.1 g.1,g.2⟩

theorem visit_step {j : Nat} {p : Pair} (h : Ready i q p)
    (fst : s.CorrectMove i q j p false) (snd : s.CorrectMove i q (j+2) p true)
    (start : (s.current i q j).L = p.before) (v : s.Visit i q j) :
    s.Guards i q j 4 ∧ (s.current i q (j+4)).L = p.after := by
  rcases v with ⟨first,second⟩ | ⟨first,b,second⟩
  · have z := s.active_move i q h fst start first
    have t := s.held_move i q second
    exact ⟨s.guard_append i q z.1 t.1,(congrArg Shape.L t.2).trans z.2⟩
  · have z : s.Guards i q j 2 ∧ (s.current i q (j+2)).L = p.before := by
      rcases first with held|ex
      · have g := s.held_move i q held
        exact ⟨g.1,(congrArg Shape.L g.2).trans start⟩
      · exact s.active_move i q h fst start ex
    have t := s.active_move i q h snd z.2 second
    exact ⟨s.guard_append i q z.1 t.1,t.2⟩

end ThinMatmul.ReaderPolicy.Setup
