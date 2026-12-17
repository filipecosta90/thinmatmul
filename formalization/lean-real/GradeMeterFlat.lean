import GradeMeterRadix

/-! Replacing both first-occurrence scans with one test against the
occupied length and mixed-radix division also handles empty schedules.
Unused capacity and both exterior wires receive grade zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5100
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open SpareCopies Layer ChainRows
variable {P h n m d t H p b c N : ℕ} {hm : 0 < m} {I J : Type}

def count (root : Bool) := if root then 9 else 8

def emit (h : ℕ) (root : Bool) (sizes : List ℕ) (occupied k : ℕ) : List Fraction :=
  let inner := if k < occupied then bank h root (extract h sizes k).2 else List.replicate (count root) zero
  [zero] ++ inner ++ [zero]

theorem emit_len (h : ℕ) (root : Bool) (sizes : List ℕ) (occupied k : ℕ) :
    (emit h root sizes occupied k).length = 1 + count root + 1 := by
  unfold emit
  dsimp only
  split <;> simp [bank_len,count,Nat.add_comm]

theorem fast_find [DecidableEq I] (s : Schedule I) (nd : s.entries.Nodup)
    (fit : s.size ≤ N) (i : Fin N) :
    (Layout.ofSchedule s fit).get i = s.entries[i.val]? := by
  change (s.entries[i.val]?.bind _) = _
  by_cases h : i.val < s.entries.length
  · have eq : Layout.addr s fit s.entries[i.val] = i := Fin.ext
      (List.get_idxOf nd (⟨i.val,h⟩ : Fin s.entries.length))
    simp [List.getElem?_eq_getElem h,eq]
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem read_two (h b c : ℕ) (l : List (SpareCopies.Factor (K hm))) (i : ℕ)
    (z : Fin b × Fin c × cells (h+1) l)
    (e : (Parallel.copies b (Parallel.copies c (Layout.cellSchedule h l))).entries[i]? = some z) :
    (extract h (dims l) i).2 = address h l z.2.2 := by
  let v := Layout.cellSchedule h l
  let r := Parallel.copies c v
  have u := (unpair (Schedule.fin b) r i z e).2
  have w := (unpair (Schedule.fin c) v _ z.2 u).2
  have mul : v.size ∣ r.size := by simp [r,Parallel.copies]
  rw [Nat.mod_mod_of_dvd _ mul] at w
  have t := extract_eq h l (i/v.size) _ _ w
  change extract h (dims l) (i%v.size + i/v.size*v.size) = _ at t
  rw [Nat.mul_comm (i/v.size),Nat.mod_add_div] at t
  exact congrArg Prod.snd t

theorem seq (a b : Ribbon hm I P) (x : I) : grades (a.seq b) x = grades b x ++ grades a x := by
  simp only [grades,Ribbon.seq,List.map_append,List.map_map,Function.comp_def,WindowPower.shift]

theorem enclosed (v : Layout I J) (src : I → Option J) (dst : J → Option I)
    (r : Ribbon hm I P) (k : J) :
    grades (enclose v src dst r) k = [0] ++ grades (place v r) k ++ [0] := by
  rw [enclose,seq,seq]
  exact (List.append_assoc ..).symm

theorem present (v : Layout I J) (r : Ribbon hm I P) (k : J) (x : I) (eq : v.get k = some x) :
    grades (place v r) k = grades r x := by
  simp [grades,place,Function.comp_def,eq]

theorem absent (v : Layout I J) (r : Ribbon hm I P) (k : J) (eq : v.get k = none) :
    grades (place v r) k = List.replicate r.bs.length 0 := by
  simp [grades,place,Function.comp_def,eq,List.map_const']

theorem dup (r : Ribbon hm I P) (k : Fin b × I) :
    grades (duplicate b r) k = grades r k.2 := by
  simp [grades,duplicate,Function.comp_def]

abbrev Slot (h b c : ℕ) (l : List (SpareCopies.Factor (K hm))) := Fin b × Fin c × cells (h+1) l

def layoutRows (h b c : ℕ) (l : List (SpareCopies.Factor (K hm))) :=
  Parallel.copies b (Parallel.copies c (Layout.cellSchedule h l))

theorem placed {l : List (SpareCopies.Factor (K hm))} [DecidableEq (Slot h b c l)]
    (room : (layoutRows h b c l).size ≤ N)
    (nd : (layoutRows h b c l).entries.Nodup)
    (src : Slot h b c l → Option (Fin N)) (dst : Fin N → Option (Slot h b c l))
    (r : Ribbon hm (cells (h+1) l) P) (root : Bool)
    (len : r.bs.length = count root)
    (rows : ∀ x, grades r x = (bank h root (address h l x)).map Fraction.read)
    (k : Fin N) :
    grades (enclose (Layout.ofSchedule _ room) src dst (duplicate b (duplicate c r))) k =
      (emit h root (dims l) (layoutRows h b c l).size k.val).map Fraction.read := by
  rw [enclosed]
  unfold emit
  dsimp only
  rw [List.map_append,List.map_append,List.map_cons,List.map_nil,zero_value]
  split
  · rename_i lt
    let x := (layoutRows h b c l).entries[k.val]
    have ok : (layoutRows h b c l).entries[k.val]? = some x := List.getElem?_eq_getElem lt
    rw [present _ _ _ x ((fast_find _ nd room k).trans ok),dup,dup,rows,read_two h b c l k.val x ok]
  · rename_i ge
    rw [absent _ _ _ ((fast_find _ nd room k).trans (List.getElem?_eq_none (Nat.le_of_not_gt ge)))]
    simp [duplicate,len,zero_value]

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
