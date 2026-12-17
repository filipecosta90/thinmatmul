import PlaceWireCount

/-! Compute both remaining dimensions of the terminal row family.
The terminal count is the same as in the actual outer source pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5400
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open PackedHistory (Batch)
open PackedRestriction (Tag tags wires Wire points box)
open SingleRun (radix price issued ranks)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
variable {n W I u d A B : ℕ} {l : List Batch}

def dotCount (n : ℕ) (l : List Batch) (a : Fin 3) (d : ℕ) :=
  let t := grow (dimension n (seed l) a) (dimension_eq n (seed l) a) d
  (⟨t.value.length,t.bits+8*(t.value.length+1)⟩ : Invoice ℕ)

theorem dot_ok (n : ℕ) (l : List Batch) (a : Fin 3) (d : ℕ) :
    (dotCount n l a d).value = (box (SingleRun.right n l a) d).length := by
  simp only [dotCount,grow_ok,PackedRestriction.points_length,PackedRestriction.box_length]

theorem dot_cost (a : Fin 3) (hl : l.length ≤ n^6) (hs : mass l ≤ n^100)
    (hd : d ≤ n^100)
    (p : 0 < (box (SingleRun.right n l a) d).length)
    (h : (box (SingleRun.right n l a) d).length ≤ W) :
    (dotCount n l a d).bits ≤ axesPrice n W+8*(W+1) := by
  rw [PackedRestriction.box_length,← PackedRestriction.points_length] at p h
  have c (i : ℕ) : (dimension n (seed l) a i).bits ≤ orderPrice n :=
    (dimension_fee n _ _ _ hl hs).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have k := grow_cost _ (dimension_eq n (seed l) a) c p h
  simp only [dotCount,grow_ok,axesPrice]
  exact Nat.add_le_add (k.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))

def form (n I u A B : ℕ) (l : List Batch) :
    Invoice (List (School n u l) × ℕ × ℕ × ℕ × ℕ) :=
  let q := setup n I u l
  let c := span (radix n) l
  let x := dotCount n l 2 c.value
  let y := dotCount n l 1 c.value
  ⟨(q.value.1,q.value.2.1,q.value.2.2,A*x.value,B*y.value),
    q.bits+c.bits+x.bits+y.bits+32*(A+B+x.value+y.value+8)^2⟩

theorem form_eq (n I u A B : ℕ) (l : List Batch) :
    (form n I u A B l).value =
      ((lanes n u l).entries,I/price n l,issued n I l,
      A*(box (SingleRun.right n l 2) (arity n l)).length,
      B*(box (SingleRun.right n l 1) (arity n l)).length) := by
  simp only [form,setup_ok,span_eq,dot_ok,arity]

def formPrice (n W : ℕ) :=
  outerPrice n W + clockFee (inputWidth n (n^6)) (n^6) (n^100) +
    (axesPrice n W+8*(W+1)) + (axesPrice n W+8*(W+1)) + 32*(W+W+W+W+8)^2

theorem form_le {s : ℕ} (f : Fin s → ℕ) (hl : l.length ≤ n^6) (hs : 1+mass l ≤ n^100)
    (hi : I ≤ W) (hu : u ≤ W) (pos : 0 < issued n I l)
    (p : 0 < (targets n l 0 (I/price n l) A B f).length)
    (z : (targets n l 0 (I/price n l) A B f).length ≤ W) :
    (form n I u A B l).bits ≤ formPrice n W := by
  have hs' : mass l ≤ n^100 := by omega
  have hd := (columns_le n l).trans hs'
  simp only [targets,MultiState.schedule,PackedDigit.cross_length,List.length_finRange] at p z
  obtain ⟨_,⟨p,z⟩⟩ := split_le p z
  obtain ⟨⟨px,zx⟩,⟨p,z⟩⟩ := split_le p z
  obtain ⟨⟨py,zy⟩,_⟩ := split_le p z
  obtain ⟨⟨_,a⟩,⟨pp,zz⟩⟩ := split_le px zx
  obtain ⟨⟨_,b⟩,⟨qq,vv⟩⟩ := split_le py zy
  simp only [form,span_eq,dot_ok,formPrice]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (setup_le hl hs hi hu pos) (span_cost _ _ hl hs'))
      (dot_cost 2 hl hs' hd pp zz)) (dot_cost 1 hl hs' hd qq vv)) ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) zz) vv) _) _)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
