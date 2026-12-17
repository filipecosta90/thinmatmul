import StraightBatchCode

namespace ThinMatmul.Straight.Add
open Panel DisjointRecovery ScanCircuit PacketRecovery

section
variable {I O : Type} [DecidableEq I] (s : Schedule I) (hs : s.entries.Nodup) (P : Add I O) (l : List O)

def reverseOn : Add O I :=
  (Record.reverse s (Schedule.fin l.length) hs (List.nodup_finRange _) (P.select l.get)).route l.get id

theorem reverseOn_spec :
    (reverseOn s hs P l).gates.length = l.length + 2*P.gates.length ∧
    (reverseOn s hs P l).eval = adjoint l P.eval := by
  obtain ⟨size,run⟩ := Record.reverse_spec s (Schedule.fin l.length) hs (List.nodup_finRange _)
    (P.select l.get)
  refine ⟨by rw [reverseOn,route_size,size,Schedule.size_fin,select_size],?_⟩
  funext x i
  rw [reverseOn,route_eval,run]
  simp only [adjoint,Schedule.fin,select_eval,Function.comp_apply,id_eq]
  congr 1
  apply List.ext_getElem
  · simp
  intro j hj hk
  simp
end

variable {D : Type} [DecidableEq D] {d : Nat} (α : Schedule D) (nd : α.entries.Nodup)
    (hd : 0 < d) (B : Nat) (large : 16^8 ≤ α.size) (many : d ≤ B)

def loadWords (d : Nat) (B : Nat) : Add (Fin B × Word d D) (Fin B × List D) :=
  load fun p => if h : p.2.length = d then some (p.1,fun j => p.2[j.val]'(h.symm ▸ j.isLt)) else none

def digitCode : Add (Fin B × Word d D) (Fin B × Key d D) :=
  let scan := scansCode (digitNetwork α nd Int) Option.isNone (coded hd) B
  ((loadWords d B).seq scan).trim fun p =>
    if p.2 ∈ extra α d then some (p.1,List.ofFn p.2) else none

include large many in
theorem digitCode_spec :
    (digitCode α nd hd B).gates.length ≤ 1000000000*B*α.size^d ∧
    (digitCode α nd hd B).eval = markedRows α := by
  let C := coded hd
  obtain ⟨hm,hr⟩ := option_letters α
  have gap : 16^8 * (options α).entries.countP Option.isNone ^ 1 ≤ α.size ^ 1 := by
    simpa [hr] using large
  let N := digitNetwork α nd Int
  obtain ⟨_,cost,_,ok,_⟩ := MarkedRows.shared N Option.isNone C.toCode (by decide)
    (by decide) many hm gap (by decide : 0 < 2) (Nat.le_of_eq (digit_cost α nd))
  have plain : IntegerGates.Plain N.gates := by
    intro c i mem
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    cases eq
  constructor
  · rw [digitCode,trim_size,seq_size,loadWords,load_size,Nat.zero_add]
    rw [Nat.mul_one] at cost
    refine Nat.le_trans (scansCode_size N Option.isNone C plain) (Nat.le_trans cost ?_)
    change _ * 8 * B * α.size ^ d * 2 ≤ _
    grind
  funext X p
  let x := fun i (j : Word d D) => X (i,j)
  have h : (loadWords d B).eval X = fun k => unlist (x k.1) k.2 := by
    funext k
    simp only [loadWords,load_eval,unlist]
    split <;> rfl
  simp only [digitCode,trim_eval,markedRows]
  split
  · rename_i hi
    have mem : List.ofFn p.2 ∈ requested N.outputs.entries Option.isNone 1 8 d :=
      List.mem_filter.mpr ⟨(WeightedRows.mem_words ..).mpr
        ⟨by simp,fun i _ => N.outputs.covers i⟩, decide_eq_true ((marked α _).mp hi)⟩
    simp only [Option.map_some,Option.getD_some,seq_eval,h]
    rw [scansCode_eval N Option.isNone C plain (fun i => unlist (x i)) _ _ mem]
    exact (ok (fun i => unlist (x i)) p.1 (List.ofFn p.2)
      (by simp) ((marked α _).mp hi)).trans (digit_forward α nd (x p.1) p.2)
  rfl

def wordsSchedule (α : Schedule D) (d B : Nat) : Schedule (Fin B × Word d D) :=
  (Schedule.fin B).pair ⟨indices α d,indices_cover α⟩

omit [DecidableEq D] in
theorem words_nd (d : Nat) (distinct : α.entries.Nodup) :
    (wordsSchedule α d B).entries.Nodup :=
  Dense.distinct_pair _ _ (List.nodup_finRange _) (indices_nodup α distinct d)

def dualCode : Add (Fin B × Key d D) (Fin B × Word d D) :=
  reverseOn (wordsSchedule α d B) (words_nd α B d nd) (digitCode α nd hd B) (marks α d B)

include large many in
theorem dualCode_spec :
    (dualCode α nd hd B).gates.length ≤ 3000000001*B*α.size^d ∧
    ∀ (y : Input (Fin B × Key d D)) i, (dualCode α nd hd B).eval y i = dual α (fun k => y (i.1,k)) i.2 := by
  obtain ⟨cost,h⟩ := digitCode_spec α nd hd B large many
  obtain ⟨size,run⟩ := reverseOn_spec (wordsSchedule α d B) (words_nd α B d nd)
    (digitCode α nd hd B) (marks α d B)
  unfold dualCode
  rw [size,run,h]
  refine ⟨?_,fun y i => reverse_eq α nd y i.1 i.2⟩
  have b := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (n:=d) (by decide : 0 < 8))) (extra_bound α large d)
  simp only [marks,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,List.length_finRange]
  have g := Nat.mul_le_mul_left B b
  grind

def faceCode (z : D) : Add (Fin B × Word d D) (Fin B × Key d D) :=
  ((send id).pair (digitCode α nd hd B)).select (fun p =>
    if p.2 ∈ extra α d then .inr p else .inl (p.1,fun i => (p.2 i).getD z))

include large many in
theorem faceCode_spec (z : D) :
    (faceCode α nd hd B z).gates.length ≤ 1000000000*B*α.size^d ∧
    ∀ (x : Input (Fin B × Word d D)) i k, k ∈ storage α d → (faceCode α nd hd B z).eval x (i,k) =
      marginal (indices α d) (fun j => x (i,j)) k := by
  obtain ⟨cost,h⟩ := digitCode_spec α nd hd B large many
  refine ⟨by rw [faceCode,select_size,pair_size,send_size,Nat.zero_add];exact cost,?_⟩
  intro x i k hk
  simp only [faceCode,select_eval,pair_eval,h]
  split
  · rename_i yes
    simp only [Sum.elim_inr,markedRows,ite_eq_left yes]
  · rename_i no
    obtain ⟨u,_,eq⟩ := List.mem_map.mp ((List.mem_append.mp hk).resolve_right no)
    exact all_fixed α nd z (fun j => x (i,j)) k ⟨u,eq.symm⟩

end ThinMatmul.Straight.Add
