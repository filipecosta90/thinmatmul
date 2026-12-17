import GradeMeterRows

/-! Extract the auxiliary position of each factor directly from a flat
row number. The factor rows are never fetched, including on a layout
defined by a first-occurrence scan. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open SpareCopies Layer
universe u
variable {F : Type u} [Lean.Grind.CommRing F] {P h n m d t H p : ℕ} {hm : 0 < m}
    {I J : Type}

private theorem decode {x : I} {y : J} (a : List I) (b : List J) (k : ℕ)
    (e : (a.flatMap fun i => b.map fun j => (i,j))[k]? = some (x,y)) :
    a[k/b.length]? = some x ∧ b[k%b.length]? = some y := by
  have pos : 0 < b.length := by
    by_contra! bad
    have : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this] at e
  induction a generalizing k with
  | nil => simp at e
  | cons i a ih =>
    rw [List.flatMap_cons] at e
    by_cases lt : k < b.length
    · rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map] at e
      rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
      cases hy : b[k]? <;> simp [hy] at e
      simp [e]
    · have le : b.length ≤ k := by omega
      rw [List.getElem?_append_right (by simpa using le),List.length_map] at e
      obtain ⟨ha,hb⟩ := ih _ e
      have cut := Nat.sub_add_cancel le
      rw [← cut,Nat.add_div_right _ pos,Nat.add_mod_right,List.getElem?_cons_succ]
      exact ⟨ha,hb⟩

theorem unpair (s : Schedule I) (v : Schedule J) (k : ℕ) (z : I × J)
    (e : (s.pair v).entries[k]? = some z) :
    s.entries[k/v.size]? = some z.1 ∧ v.entries[k%v.size]? = some z.2 :=
  decode s.entries v.entries k e

def extract (h : ℕ) : List ℕ → ℕ → ℕ × List ℕ
  | [], k => (k,[])
  | a::l, k =>
    let y := extract h l k
    let i := y.1/a
    (i/(h+1), (i%(h+1)) :: y.2)

def dims (l : List (SpareCopies.Factor F)) := l.map (fun a => a.rows.size)

private theorem in_range {x : I} {l : List I} {k : ℕ} (e : l[k]? = some x) :
    k < l.length := by
  by_contra! no
  rw [List.getElem?_eq_none no] at e
  contradiction

theorem extract_eq (h : ℕ) (l : List (SpareCopies.Factor F)) (q k : ℕ)
    (z : cells (h+1) l) (e : (Layout.cellSchedule h l).entries[k]? = some z) :
    extract h (dims l) (k+q*(Layout.cellSchedule h l).size) = (q,address h l z) := by
  induction l generalizing q k with
  | nil =>
    have hk : k < 1 := in_range e
    change (k+q*1,[]) = (q, ([] : List ℕ))
    simp [show k = 0 by omega]
  | cons a l ih =>
    let u := Layout.cellSchedule h l
    let v := (Schedule.fin (h+1)).pair a.rows
    obtain ⟨head,tail⟩ := unpair v u k z e
    obtain ⟨hi,hj⟩ := unpair (Schedule.fin (h+1)) a.rows (k/u.size) z.1 head
    have ht : k/u.size/a.rows.size = z.1.1.val := by
      change (List.finRange (h+1))[k/u.size/a.rows.size]? = some z.1.1 at hi
      have b := in_range hi
      rw [List.getElem?_eq_getElem b,List.getElem_finRange] at hi
      exact congrArg Fin.val (Option.some.inj hi)
    have split : k+q*(Layout.cellSchedule h (a::l)).size =
        k%u.size+(k/u.size+q*v.size)*u.size := by
      change k+q*(v.pair u).size = _
      rw [Schedule.size_pair,Nat.add_mul,Nat.mul_assoc,
        ← Nat.add_assoc, Nat.mul_comm (k/u.size),Nat.mod_add_div]
    have step := ih (k/u.size+q*v.size) (k%u.size) z.2 tail
    have nz : 0 < a.rows.size := List.length_pos_of_mem (a.rows.covers z.1.2)
    change extract h (dims l) (k%u.size+(k/u.size+q*v.size)*u.size) = _ at step
    simp only [dims] at step
    simp only [dims,List.map_cons,extract,split,step,address]
    have eq : (k/u.size+q*v.size)/a.rows.size = z.1.1.val + q*(h+1) := by
      dsimp only [v]
      rw [Schedule.size_pair,Schedule.size_fin,← Nat.mul_assoc,Nat.add_mul_div_right _ _ nz,ht]
    rw [eq,Nat.add_mul_div_right _ _ (Nat.succ_pos _),Nat.div_eq_of_lt z.1.1.isLt,
      Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt z.1.1.isLt]

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
