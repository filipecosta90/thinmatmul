import StraightMarginalCode

namespace ThinMatmul.Straight.Add
open Panel DisjointRecovery ScanCircuit

section
variable {D I : Type} [DecidableEq D] [DecidableEq I] {d : Nat} (α : Schedule D)
    (nd : α.entries.Nodup) (hd : 0 < d) (l : List I)
    (large : 16^8 ≤ α.size) (many : d ≤ l.length)

def faceOn (z : D) : Add (I × Word d D) (I × Key d D) :=
  ((faceCode α nd hd l.length z).route (fun p => (l.get p.1,p.2)) id).trim fun p =>
    if h : p.1 ∈ l then some (number _ _ h,p.2) else none

include large many in
theorem faceOn_spec (z : D) :
    (faceOn α nd hd l z).gates.length ≤ 1000000000*l.length*α.size^d ∧
    ∀ (x : Input (I × Word d D)) i, i ∈ l → ∀ k, k ∈ storage α d →
      (faceOn α nd hd l z).eval x (i,k) = marginal (indices α d) (fun j => x (i,j)) k := by
  obtain ⟨cost,run⟩ := faceCode_spec α nd hd l.length large many z
  refine ⟨by rw [faceOn,trim_size,route_size];exact cost,?_⟩
  intro x i hi k hk
  simp only [faceOn,trim_eval,dite_eq_left hi,Option.map_some,Option.getD_some,route_eval,
    id_eq,run _ _ _ hk,Function.comp_apply,get_number]

def dualOn : Add (I × Key d D) (I × Word d D) :=
  ((dualCode α nd hd l.length).route (fun p => (l.get p.1,p.2)) id).trim fun p =>
    if h : p.1 ∈ l then some (number _ _ h,p.2) else none

include large many in
theorem dualOn_spec :
    (dualOn α nd hd l).gates.length ≤ 3000000001*l.length*α.size^d ∧
    ∀ (x : Input (I × Key d D)) i, i ∈ l → ∀ j,
      (dualOn α nd hd l).eval x (i,j) = dual α (fun k => x (i,k)) j := by
  obtain ⟨cost,run⟩ := dualCode_spec α nd hd l.length large many
  refine ⟨by rw [dualOn,trim_size,route_size];exact cost,?_⟩
  intro x i hi j
  simp only [dualOn,trim_eval,dite_eq_left hi,Option.map_some,Option.getD_some,route_eval,
    id_eq,run,Function.comp_apply,get_number]
end

variable {n Q s : Nat} (B : Batch Q s n) (g : B.Ready)

def arrayCode : Add (source Q s) (BLabel B × BRow B) :=
  (faceOn B.alpha B.nd B.sep.1 (long B) B.z).route (fun u =>
    (rank B.pq (short B) u.2,pairIndex B.alpha B.z B.ps (B.C u.2) u.1)) Prod.swap

include g in
theorem arrayCode_spec :
    (arrayCode B).gates.length ≤ 1000000000*(long B).length*B.alpha.size^B.t ∧
    ∀ (x : Input (source Q s)) k, k ∈ store B → ∀ i,
      (arrayCode B).eval x (k,i) = array B x k i := by
  have shortCount : B.t ≤ (long B).length := by
    rw [long,indices_size,g.full]
    exact g.dims.1
  obtain ⟨cost,run⟩ := faceOn_spec B.alpha B.nd B.sep.1 (long B) g.large shortCount B.z
  refine ⟨by rw [arrayCode,route_size];exact cost,?_⟩
  intro x k hk i
  rw [arrayCode,route_eval,Prod.swap_prod_mk,run _ _ (indices_cover ..) _ hk]
  rfl

def leftCode : Add (source Q s) (Fin (keys B).length) :=
  let P := faceOn B.alpha B.nd (ready_d g).1 (store B) B.z
  ((arrayCode B).tap P).select fun j =>
    match (keys B).get j with
    | (k,.inl i) => .inl (k,i)
    | (k,.inr (_,_,v)) => .inr (k,v)

theorem leftCode_spec :
    (leftCode B g).gates.length ≤ 3000000000*(Q*s*s) ∧ (leftCode B g).eval = left B := by
  obtain ⟨c₁,h₁⟩ := arrayCode_spec B g
  obtain ⟨c₂,h₂⟩ := faceOn_spec B.alpha B.nd (ready_d g).1 (store B)
    g.large (ready_d g).2 B.z
  constructor
  · rw [leftCode,select_size,tap_size]
    refine Nat.le_trans (Nat.add_le_add c₁ c₂) ?_
    rw [long,indices_size,g.full,← B.many]
    have a := Nat.mul_le_mul_right (s*s) (Nat.mul_le_mul_left 1000000000 g.storage_length.2)
    unfold store
    grind
  funext x i
  obtain ⟨hk,hq⟩ := key_mem B i
  simp only [leftCode,select_eval,tap_eval,left]
  generalize (keys B).get i = t at *
  rcases t with ⟨k,i|⟨j,l,q⟩⟩
  · exact h₁ _ _ hk _
  have em : q ∈ storage B.alpha B.d := by
    rcases List.mem_append.mp hq with e|e
    · simp at e
    obtain ⟨j',_,hj⟩ := List.mem_flatMap.mp e
    obtain ⟨l',hl,hg⟩ := List.mem_flatMap.mp hj
    obtain ⟨q',mem,eq⟩ := List.mem_map.mp hg
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq) |>.imp_right Prod.mk.inj
    exact storage_covers B.alpha _ (.inl (groups_stored _ _ _
      (g.far j' l' (of_decide_eq_true (List.mem_filter.mp hl).2)) q' mem))
  change _ ∈ store B at hk
  refine Eq.trans (h₂ _ k hk q em) ?_
  exact congrArg (fun v => marginal (long B) v q) (funext (fun i => h₁ x k hk i))

end ThinMatmul.Straight.Add
