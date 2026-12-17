import StraightBatches
namespace ThinMatmul.Straight
open Panel DisjointRecovery ScanCircuit PacketRecovery
open Transpose (basis put)
variable {A D I : Type} [DecidableEq D] {B d : Nat}
    (α : Schedule D) (nd : α.entries.Nodup) (large : 16^8 ≤ α.size)
    (hd : 0 < d) (many : d ≤ B)

def markedRows (x : Input (Fin B × Word d D)) (p : Fin B × Key d D) : Int :=
  if p.2 ∈ extra α d then marginal (indices α d) (fun i => x (p.1,i)) p.2 else 0

include nd large hd many in
theorem rows : Can (1000000000*B*α.size^d) (markedRows (B:=B) (d:=d) α) := by
  let C := sparseCode hd
  obtain ⟨hm,hr⟩ := option_letters α
  have gap : 16^8 * (options α).entries.countP Option.isNone ^ 1 ≤ α.size ^ 1 := by
    simpa [hr] using large
  let N := digitNetwork α nd Int
  obtain ⟨_,cost,_,ok,_⟩ := MarkedRows.shared N Option.isNone C.toCode (by decide)
    (by decide) many hm gap (by decide : 0 < 2) (Nat.le_of_eq (digit_cost α nd))
  have plain : IntegerGates.Plain N.gates := by
    intro c i
    intro mem
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    cases eq
  intro A r X z h
  let x := fun a (j : Fin B) (i : Word d D) => X a (j,i)
  have all := scans N Option.isNone C plain (fun a i => unlist (x a i)) z (by
    intro i j
    simp only [unlist]
    split <;> first | exact h _ | exact z)
  rw [Nat.mul_one] at cost
  refine (all.relax (Nat.le_trans cost ?_)).post ?_
  · change _ * 8 * B * α.size ^ d * 2 ≤ _
    grind
  · intro s up val p
    simp only [markedRows]
    split
    · rename_i hi
      have mem : List.ofFn p.2 ∈ requested N.outputs.entries Option.isNone 1 8 d :=
        List.mem_filter.mpr ⟨(WeightedRows.mem_words ..).mpr
          ⟨by simp,fun i _ => N.outputs.covers i⟩, decide_eq_true ((marked α _).mp hi)⟩
      have eq := fun a => (ok (fun i => unlist (x a i)) p.1 (List.ofFn p.2)
        (by simp) ((marked α _).mp hi)).trans (digit_forward α nd (x a p.1) p.2)
      exact (funext eq) ▸ val p.1 _ mem
    exact up z

def marks (α : Schedule D) (d B : Nat) :=
  (List.finRange B).flatMap fun i => (extra α d).map (i,·)

include nd in
theorem reverse_eq (Y : Input (Fin B × Key d D)) (i : Fin B) (q : Word d D) :
    adjoint (marks α d B) (markedRows α) Y (i,q) =
      dual α (fun k => Y (i,k)) q := by
  change total ((List.finRange B).flatMap _) _ = _
  rw [sum_flat]
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) i _).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro j _
  rw [total_map]
  have atKey (k : Key d D) (hk : k ∈ extra α d) :
      markedRows α (basis (i,q)) (j,k) =
        if i = j ∧ clip (free k) q = k then 1 else 0 := by
    simp only [markedRows,ite_eq_left hk]
    refine Eq.trans ?_ ((total_delta _ (indices_nodup α nd d) q _).trans
      (ite_eq_left (indices_cover _ _)))
    apply total_congr
    intro t _
    simp only [basis,put,Prod.mk.injEq]
    grind
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply total_congr
    intro k hk
    rw [atKey k hk]
    split <;> simp_all
  rw [ite_eq_right eq]
  refine Eq.trans ?_ (total_zero (extra α d))
  apply total_congr
  intro k hk
  simp only [atKey k hk,eq,false_and,ite_false,Int.zero_mul]

include nd large hd many in
theorem dual_rows : Can (3000000001*B*α.size^d) (fun y : Input (Fin B × Key d D) =>
    fun v : Fin B × Word d D => dual α (fun k => y (v.1,k)) v.2) := by
  have cost := (rows α nd large hd many).reverse (marks α d B)
  refine (cost.relax ?_).congr (fun y i => reverse_eq α nd y i.1 i.2)
  have b := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (n:=d) (by decide : 0 < 8))) (extra_bound α large d)
  simp only [marks,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,List.length_finRange]
  have g := Nat.mul_le_mul_left B b
  grind

end ThinMatmul.Straight
