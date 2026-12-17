import RamPortStack

/-! Tagged ports for the three integer combiners. Arithmetic value
generation is separate. The gate accounting charges tag creation,
rewiring old gate lists, and queries at every bridge. -/
namespace ThinMatmul.WordRAM.Flat.Registers.Wired
open Transpose GroupedRect BatchBuilder
variable {I O J R T : Type} {t s k r : ℕ} {P : Network ℤ I O}

def ports (p : Wired P t) (u : Schedule J) (nu : u.entries.Nodup) (f : J → O) :
    Wired (Bank.ports P u nu f) t :=
  ⟨⟨p.data.list,p.data.exact,p.data.cost,p.data.bound⟩,p.src,p.dst ∘ f,
    p.src_ok,fun j => p.dst_ok (f j),p.src_fee,fun j => p.dst_fee (f j)⟩

def link {Q : Network ℤ O J} (p : Wired P t) (q : Wired Q s) :
    Wired (Link.link P Q) (t+s+64) where
  src i := (.inl (p.src i).1,(p.src i).2+8)
  dst j := (.inr (q.dst j).1,(q.dst j).2+8)
  src_ok i := congrArg Sum.inl (p.src_ok i)
  dst_ok i := congrArg Sum.inr (q.dst_ok i)
  src_fee i := by dsimp only;have := p.src_fee i;omega
  dst_fee i := by dsimp only;have := q.dst_fee i;omega
  data := {
    list := p.data.list.map (Link.move Sum.inl) ++
      Q.inputs.entries.map (Link.bridge (fun i => (p.dst i).1) (fun i => (q.src i).1)) ++
      q.data.list.map (Link.move Sum.inr)
    exact := by
      rw [p.data.exact,q.data.exact,funext p.dst_ok,funext q.src_ok]
      rfl
    cost := p.data.cost+q.data.cost+Q.inputs.size*(t+s) +
      64*(p.data.list.length+Q.inputs.size+q.data.list.length+1)
    bound := by
      simp only [p.data.exact,q.data.exact,Link.link,List.length_append,List.length_map,Schedule.size]
      rw [add_mul (t+s) 64]
      apply Nat.add_le_add _ le_rfl
      apply (Nat.add_le_add (Nat.add_le_add p.data.bound q.data.bound) le_rfl).trans
      nlinarith only [Nat.zero_le (t*Q.gates.length),Nat.zero_le (s*P.gates.length)] }

def graft {Q : Network ℤ J T} (p : Wired P t) (q : Wired Q s) (f : J → O) :
    Wired (Bank.graft P Q f) (t+s+64) :=
  let x := (p.ports Q.inputs Q.inDistinct f).link q
  { data := ⟨x.data.list,x.data.exact,x.data.cost,x.data.bound⟩
    src := x.src
    dst := Sum.elim (fun i => (.inl (p.dst i).1,(p.dst i).2+8))
      (fun j => (.inr (q.dst j).1,(q.dst j).2+8))
    src_ok := x.src_ok
    dst_ok := by
      intro i;cases i with
      | inl i => exact congrArg Sum.inl (p.dst_ok i)
      | inr j => exact congrArg Sum.inr (q.dst_ok j)
    src_fee := x.src_fee
    dst_fee := by
      intro i;cases i with
      | inl i => simp only [Sum.elim_inl];have := p.dst_fee i;omega
      | inr j => simp only [Sum.elim_inr];have := q.dst_fee j;omega }

def initial [DecidableEq I] (x : Schedule I) (h : x.entries.Nodup) :
    Wired (start x h) 8 :=
  ⟨⟨[],rfl,0,Nat.zero_le _⟩,fun i => (.inl i,8),fun j => (j,4),
    fun _ => rfl,fun _ => rfl,fun _ => le_rfl,fun _ => by dsimp only;decide⟩

def forked [DecidableEq I] (x : Schedule I) (nd : x.entries.Nodup)
    {Q : Network ℤ I T} (p : Wired P t) (q : Wired Q s)
    (y : Schedule J) (ny : y.entries.Nodup) (f : J → O ⊕ T) :
    Wired (fork x nd P Q y ny f) (8+t+64+s+64) :=
  ports (graft (graft (initial x nd) p Sum.inl) q (Sum.inl ∘ Sum.inl)) _ _ _

def scale [DecidableEq I] (x : Schedule I) (h : x.entries.Nodup) (c : ℤ) :
    Wired (MergeBatch.scale x h c) 16 :=
  ⟨⟨(MergeBatch.scale x h c).gates,rfl,16*(MergeBatch.scale x h c).gates.length,
    Nat.mul_le_mul_left _ (Nat.le_succ _)⟩,
    fun i => (i,4),fun j => (j,4),fun _ => rfl,fun _ => rfl,fun _ => by dsimp only;decide,
    fun _ => by dsimp only;decide⟩

def decoder [DecidableEq I] (x : Schedule I) (nd : x.entries.Nodup)
    {P : Network ℤ (Fin k) I} {Q : Network ℤ (Fin r) I} (p : Wired P t) (q : Wired Q s)
    (c : ℤ) : Wired (decoders x nd P Q c) (t+s+300) :=
  (adjoint (forked x nd (adjoint (link p (scale x nd c))) (adjoint q) _ _ _)).widen (by omega)

theorem longer (l : List (Gate ℤ R)) : l.length ≤ (l.flatMap IntegerGates.expand).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h : 0 < (IntegerGates.expand i).length := by
      cases i <;> simp [IntegerGates.expand]
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

def lower (p : Wired P t) : Wired (IntegerGates.lower P) (t+32) where
  src i := (.inl (p.src i).1,(p.src i).2+8)
  dst j := (.inl (p.dst j).1,(p.dst j).2+8)
  src_ok i := congrArg Sum.inl (p.src_ok i)
  dst_ok i := congrArg Sum.inl (p.dst_ok i)
  src_fee i := by dsimp only; have := p.src_fee i;omega
  dst_fee i := by dsimp only; have := p.dst_fee i;omega
  data := {
    list := p.data.list.flatMap IntegerGates.expand
    exact := by rw [p.data.exact];rfl
    cost := p.data.cost + 32*((p.data.list.flatMap IntegerGates.expand).length+1)
    bound := by
      rw [p.data.exact,add_mul t 32]
      exact Nat.add_le_add (p.data.bound.trans
        (Nat.mul_le_mul_left t (Nat.succ_le_succ (longer _)))) le_rfl }

end ThinMatmul.WordRAM.Flat.Registers.Wired
