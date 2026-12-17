import StraightFace

namespace ThinMatmul.Straight.Add
open Panel DisjointRecovery ScanCircuit
variable {n Q s : Nat} (B : Batch Q s n) (g : B.Ready)

abbrev RoutePort := BLabel B × BWord B × BPos B

def routeCode : Add (columns Q s n) (RoutePort B) :=
  load fun v => (Panel.select (short B) B.ss v.2.1 v.1).map fun S =>
    (rank B.pq (short B) v.2.1,position B.alpha B.z B.ps (compl (B.C v.2.1)) v.2.2,
      rank B.pn B.ss S)

theorem routeCode_eval (y : Input (columns Q s n)) (k : BLabel B) (j : BWord B) (i : BPos B) :
    (routeCode B).eval y (k,j,i) = routing B y k j i := by
  simp only [routeCode,load_eval,routing,Panel.route]
  cases Panel.select (short B) B.ss j k <;> rfl

def feedOne (k : BLabel B) (i : BPos B) : Add (RoutePort B) Unit :=
  (load (fun j => if free i = compl (B.C j) then some (k,j,i) else none)).seq (totalCode (short B))

def feedCode : Add (RoutePort B) (BLabel B × BPos B) :=
  (collect (fun k => collect (feedOne B k) (extra B.alpha B.d)) (store B)).select
    (fun p => (p.1,p.2,()))

theorem feedCode_size : (feedCode B).gates.length ≤
    (store B).length*((extra B.alpha B.d).length*(short B).length) := by
  rw [feedCode,select_size]
  apply collect_size
  intro k _
  apply collect_size
  intro i _
  rw [feedOne,seq_size,load_size,totalCode_size,Nat.zero_add]
  exact Nat.le_refl _

theorem feedCode_eval (y : Input (columns Q s n)) (k : BLabel B) (hk : k ∈ store B)
    (i : BPos B) (hi : i ∈ extra B.alpha B.d) :
    (feedCode B).eval ((routeCode B).eval y) (k,i) = feed (short B) (routing B y k) B.C i := by
  rw [feedCode,select_eval,collect_eval _ _ _ _ hk,collect_eval _ _ _ _ hi,
    feedOne,seq_eval,totalCode_eval]
  unfold feed Panel.total
  congr 2
  funext j
  rw [load_eval]
  split
  · exact routeCode_eval B y k j i
  rfl

def rightCode : Add (columns Q s n) (Fin (keys B).length) :=
  let P := (feedCode B).seq (dualOn B.alpha B.nd (ready_d g).1 (store B))
  ((routeCode B).tap P).select fun i =>
    match (keys B).get i with
    | (k,.inl t) => .inr (k,t)
    | (k,.inr (_,h,v)) => .inl (k,h,hide (compl (B.C h)) v)

theorem rightCode_spec :
    (rightCode B g).gates.length ≤ 6000000004*(Q*s*s) ∧ (rightCode B g).eval = right B := by
  obtain ⟨cost,h⟩ := dualOn_spec B.alpha B.nd (ready_d g).1 (store B) g.large (ready_d g).2
  constructor
  · rw [rightCode,select_size,tap_size,routeCode,load_size,Nat.zero_add,seq_size]
    refine Nat.le_trans (Nat.add_le_add (feedCode_size B) cost) ?_
    rw [short,indices_size,← B.many,g.full]
    have a := Nat.mul_le_mul_right (s*s) (Nat.mul_le_mul_left 3000000001 g.storage_length.2)
    have b := g.feed
    unfold store
    grind
  funext y i
  obtain ⟨hk,_⟩ := key_mem B i
  simp only [rightCode,select_eval,tap_eval,right]
  generalize (keys B).get i = t at *
  rcases t with ⟨k,t|⟨j,m,r⟩⟩
  · change k ∈ store B at hk
    simp only [Sum.elim_inr,seq_eval,h _ _ hk,yVal]
    refine Eq.trans ?_ (feed_correct B.alpha B.nd (short B) (routing B y k) B.C B.half t)
    apply total_congr
    intro i hi
    simp only [feedCode_eval B y k hk i hi]
  exact routeCode_eval B y k m _

end ThinMatmul.Straight.Add
