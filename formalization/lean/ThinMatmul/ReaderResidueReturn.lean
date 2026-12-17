import ThinMatmul.ReaderResidueAlignment

/-!
# The returned monomial and shared index

After a split the ordinary shared index stores a repetition, a parallel
split and an ordinary child coordinate. The exchange index stores only
the first two. These equations identify both ends of the diagonal with
their physical slots, using the same axis order as the two matrices.
-/

namespace ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap
open ThinMatmul.Copies (major minor combine)
variable {d h n v w b c : Nat} {s : Bool}

def pairIndex (b : Nat) (hc : 0 < c) : Iso (Fin (b*c)) (Fin b × Fin c) where
  run i := (major hc i,minor hc i)
  undo x := combine x.1 x.2
  left i := Copies.join_split hc i
  right x := by simp

def ordChildIndex (s : Bool) (n v : Nat) :
    Iso (Fin (next s false n v)) (Fin (v/a0 s n) × Fin (n+1) × Fin (p s n+1)) :=
  let u := pairIndex (v/a0 s n) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (p s n)))
  let j := pairIndex (n+1) (Nat.succ_pos (p s n))
  { run := fun x => ((u.run x).1,j.run (u.run x).2)
    undo := fun x => u.undo (x.1,j.undo x.2)
    left := by intro x; simp [j.left]; exact u.left x
    right := by intro x; simp [u.right,j.right] }

def exChildIndex (s : Bool) (n v : Nat) :
    Iso (Fin (next s true n v)) (Fin (v/a1 s n) × Fin (n+1)) :=
  let u := pairIndex (v/a1 s n) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos 0))
  let j := pairIndex (n+1) (Nat.succ_pos 0)
  { run := fun x => ((u.run x).1,(j.run (u.run x).2).1)
    undo := fun x => u.undo (x.1,j.undo (x.2,0))
    left := by
      intro x
      have e : (j.run (u.run x).2).2 = 0 := Fin.ext (by omega)
      rw [← e]
      simp [j.left]; exact u.left x
    right := by intro x; simp [u.right,j.right] }

def ordinaryChild (s : Bool) (n v w : Nat) (hd : 0 < d) (hh : 0 < h)
    (div : d ∣ h) (t : Fin d) :
    Iso (Slot hd t (next s false n v) w (n*h))
      ((Fin w × Fin (v/a0 s n)) × OrdGrid s n hd h t) :=
  let m := monomial hd hh div t n
  let a := ordChildIndex s n v
  { run := fun z =>
      ((z.2.1,(a.run z.1).1),(m.run z.2.2).1,(a.run z.1).2.1,(a.run z.1).2.2,(m.run z.2.2).2)
    undo := fun x =>
      (a.undo (x.1.2,x.2.2.1,x.2.2.2.1),x.1.1,m.undo (x.2.1,x.2.2.2.2))
    left := by intro x; simp [a.left,m.left]
    right := by intro x; simp [a.right,m.right] }

def exchangeChild (s : Bool) (n v w : Nat) (hd : 0 < d) (hh : 0 < h)
    (div : d ∣ h) (t : Fin d) :
    Iso (Slot hd t.rev (next s true n v) w (a1 s n*h))
      ((Fin w × Fin (v/a1 s n)) × ExGrid s n hd h t.rev) :=
  let m := monomial hd hh div t.rev (a1 s n)
  let a := exChildIndex s n v
  { run := fun z =>
      ((z.2.1,(a.run z.1).1),(m.run z.2.2).1,(a.run z.1).2,(m.run z.2.2).2)
    undo := fun x =>
      (a.undo (x.1.2,x.2.2.1),x.1.1,m.undo (x.2.1,x.2.2.2))
    left := by intro x; simp [a.left,m.left]
    right := by intro x; simp [a.right,m.right] }

def ordinaryReturn (s : Bool) (hn : 0 < n) (hd : 0 < d) (hh : 0 < h)
    (div : d ∣ h) (t : Fin d) (w : Nat) (dv : a0 s n ∣ v) :
    Iso (Slot hd t v w ((n+1)*h)) (Slot hd t (next s false n v) w (n*h)) :=
  let a := arrange hd hh div t n w (Nat.mul_pos (Nat.succ_pos _) hn) dv
  let e := a.thenDo (toOrdinary s hn hd t h v w)
  e.thenDo (ordinaryChild s n v w hd hh div t).inverse

def exchangeReturn (s : Bool) (hn : 0 < n) (hd : 0 < d) (hh : 0 < h)
    (div : d ∣ h) (t : Fin d) (w : Nat) (dv : a1 s n ∣ v) :
    Iso (Slot hd t v w ((n+1)*h)) (Slot hd t.rev (next s true n v) w (a1 s n*h)) :=
  let a := arrange hd hh div t n w (width_pos (second := s) (branch := true) hn) dv
  let e := a.thenDo (toExchange s n hd div t v w)
  e.thenDo (exchangeChild s n v w hd hh div t).inverse

theorem ordinary_emits (s : Bool) (hn : 0 < n) (hd : 0 < d) (hh : 0 < h)
    (div : d ∣ h) (t : Fin d) (dv : Ready s n v)
    (x : Slot hd t v w ((n+1)*h)) (digit : Fin (width s false n)) :
    let i := ((monomial hd hh div t (n+1)).run x.2.2).2
    let y := ReaderSwap.digit (width_pos (second := s) (branch := false) hn) (dv false) x.1
    let c := combine i (major (H := p s n+1) hn y)
    let z : Digit s n := ⟨false,digit⟩
    emit hn dv false (route hn dv (z,x.1)).2 c =
      (z,((ordinaryReturn s hn hd hh div t w (dv false)).run x).1) := by
  let c := combine ((monomial hd hh div t (n+1)).run x.2.2).2
    (major (H := p s n+1) hn (ReaderSwap.digit (width_pos (second := s) (branch := false) hn) (dv false) x.1))
  have e := ReaderSwap.diagonal (width_pos hn) (dv false) (digit,x.1) c
  exact congrArg (fun z => ((⟨false,z.1⟩ : Digit s n),z.2)) e

theorem exchange_emits (s : Bool) (hn : 0 < n) (hd : 0 < d) (hh : 0 < h)
    (div : d ∣ h) (t : Fin d) (dv : Ready s n v)
    (x : Slot hd t v w ((n+1)*h)) (digit : Fin (width s true n)) :
    let i := ((monomial hd hh div t (n+1)).run x.2.2).2
    let c := combine i (0 : Fin 1)
    let z : Digit s n := ⟨true,digit⟩
    emit hn dv true (route hn dv (z,x.1)).2 c =
      (z,((exchangeReturn s hn hd hh div t w (dv true)).run x).1) := by
  let c := combine ((monomial hd hh div t (n+1)).run x.2.2).2 (0 : Fin 1)
  have e := ReaderSwap.diagonal (width_pos hn) (dv true) (digit,x.1) c
  exact congrArg (fun z => ((⟨true,z.1⟩ : Digit s n),z.2)) e

end ThinMatmul.ReaderResidue
