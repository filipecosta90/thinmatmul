import RamFlatCost

/-! A physical template request can be answered by reading the
finite archive, replaying it and performing the required crop and
orientation. The resulting code is identical to the stage code
on the script, so every earlier packed correctness statement applies. -/
namespace ThinMatmul.WordRAM
open Straight
variable {a b c : ℕ}

def Named.provide (u : Named a b c) : Backend := fun x y z _ =>
  if p : a=x ∧ b=y ∧ c=z then
    some (cast (show Named a b c = Named x y z by rw [p.1,p.2.1,p.2.2]) u)
  else none

theorem Named.provide_ok (u : Named a b c) (n : ℕ) : u.provide a b c n = some u := by
  simp [provide]

namespace Flat

structure Data (a b c : ℕ) where
  count : ℕ
  records : Archive a c count 3
  room : b ≤ count

def store (u : Offer a b c) : Data a b c := ⟨_,extract u.script,u.enough⟩

namespace Data

def last (v : Data a b c) : Named a c b :=
  let p := replay v.records
  ⟨p.P.cropCode le_rfl le_rfl v.room,p.eq⟩

def middle (v : Data a b c) : Named a b c :=
  let p := v.last
  letI := p.eq
  ⟨p.P.reorient,p.eq⟩

theorem last_store (u : Offer a b c) : (store u).last = u.last.run := by
  unfold store last
  dsimp only
  rw [replay_exact u.script]
  rfl

theorem middle_store (u : Offer a b c) : (store u).middle = u.middle.run := by
  unfold middle
  rw [last_store]
  rfl

def Loaded (v : Data a b c) :=
  v.records.Bounded v.records.size ∧ v.records.unpackCost ≤ 40000*(v.records.size+1)^3

theorem loaded (u : Offer a b c) : (store u).Loaded :=
  ⟨Archive.bounded u.script _ le_rfl,Archive.polynomial _⟩

end Data
end Flat

namespace Provision
variable {q : Request} {result : Backend → Prop}

theorem archived_middle (h : Provision q false result) :
    ∃ v : Flat.Data q.a q.b q.c, v.Loaded ∧ result v.middle.provide := by
  obtain ⟨u,ok,_⟩ := h.possible
  obtain ⟨good,limit⟩ := u.middle.available ok
  refine ⟨Flat.store u,Flat.Data.loaded u,h.run _ ?_⟩
  rw [Flat.Data.middle_store]
  exact ⟨_,Named.provide_ok _ _,good,limit⟩

theorem archived_last (h : Provision q true result) :
    ∃ v : Flat.Data q.a q.b q.c, v.Loaded ∧ result v.last.provide := by
  obtain ⟨u,_,ok⟩ := h.possible
  obtain ⟨good,limit⟩ := u.last.available ok
  refine ⟨Flat.store u,Flat.Data.loaded u,h.run _ ?_⟩
  rw [Flat.Data.last_store]
  exact ⟨_,Named.provide_ok _ _,good,limit⟩

end Provision
end ThinMatmul.WordRAM
