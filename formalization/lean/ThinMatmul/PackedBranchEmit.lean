import ThinMatmul.PackedBranchReady

/-!
# Returning the shared index on the two children

The recovered pair combines the independent split number and the
returned dot coordinate. The branch matrix has a single shift factor
and the full diagonal on the new digit and shared index.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
open ThinMatmul.PackedDigit (cross cross_nodup cross_length)
open ThinMatmul.Copies (major minor combine)
universe u
variable {K : Type u} [CommRing K] {s q : Bool} {n v m a b c L : Nat}

theorem side_nd (n m b : Nat) (q : Bool) : (side n m b q).Nodup := by
  apply List.Pairwise.map _ _ (cells_nd ..)
  intro x y ne e
  simp only [Prod.mk.injEq] at e
  have h := congrArg Fin.val e.2.1
  exact ne (Prod.ext e.1 (Prod.ext (Fin.ext h) (Fin.ext e.2.2)))

theorem leaf_nd (n m a b c : Nat) (q : Bool) : (leaf K n m a b c q).Distinct :=
  ⟨List.nodup_finRange _,side_nd ..,side_nd ..⟩

abbrev Mark (s q : Bool) (n v : Nat) :=
  Fin (ReaderSwap.width s q n) × Fin (next s q n v)

def marks (s q : Bool) (n v : Nat) :=
  cross (List.finRange (ReaderSwap.width s q n)) (List.finRange (next s q n v))

theorem marks_count (ready : Ready s n v) (q : Bool) :
    (marks s q n v).length = (n+1)*v*mult s q n := by
  simpa [marks,cross_length] using proportion (ready q)

theorem marks_nd (s q : Bool) (n v : Nat) : (marks s q n v).Nodup :=
  cross_nodup (List.nodup_finRange _) (List.nodup_finRange _)

theorem mult_pos (s q : Bool) (n : Nat) : 0 < mult s q n := by
  cases q <;> exact Nat.succ_pos _

theorem ret_pos (s q : Bool) (n : Nat) : 0 < returned s q n :=
  Nat.mul_pos (Nat.succ_pos _) (mult_pos ..)

def sendBack (ready : Ready s n v) (q : Bool) (z : Mark s q n v) :
    Fin (n+1) × Fin (mult s q n) × Fin v :=
  let p := recover (ready q) (ret_pos s q n) z
  (major (mult_pos s q n) p.2,minor (mult_pos s q n) p.2,p.1)

def receive (hn : 0 < n) (ready : Ready s n v) (q : Bool)
    (z : Fin (n+1) × Fin (mult s q n) × Fin v) : Mark s q n v :=
  redistribute (width_pos hn) (ready q) (z.2.2,combine z.1 z.2.1)

theorem send_receive (hn : 0 < n) (ready : Ready s n v) (q : Bool)
    (z : Fin (n+1) × Fin (mult s q n) × Fin v) :
    sendBack ready q (receive hn ready q z) = z := by
  simp only [sendBack,receive,recover_redistribute]
  simp

theorem receive_send (hn : 0 < n) (ready : Ready s n v) (q : Bool) (z : Mark s q n v) :
    receive hn ready q (sendBack ready q z) = z := by
  simp only [sendBack,receive]
  have e := Copies.join_split (mult_pos s q n) (recover (ready q) (ret_pos s q n) z).2
  rw [e]
  exact redistribute_recover (width_pos hn) (ready q) (ret_pos s q n) z

theorem send_inj (hn : 0 < n) (ready : Ready s n v) (q : Bool) :
    Function.Injective (sendBack ready q) := by
  intro x y h
  simpa only [receive_send] using congrArg (receive hn ready q) h

theorem mult_le (s q : Bool) (n : Nat) : mult s q n ≤ p s n + 1 :=
  width_le _ _

def posted (ready : Ready s n v) (q : Bool) (x : Fin L × Mark s q n v) :
    Address (n+1) (p s n) × Fin v :=
  let y := sendBack ready q x.2
  ((y.1,Fin.castLE (mult_le s q n) y.2.1,x.1.val),y.2.2)

theorem posted_mem (ready : Ready s n v) (q : Bool) (x : Fin L × Mark s q n v) :
    posted ready q x ∈ cross (side (n+1) (p s n) L q) (List.finRange v) := by
  let y := sendBack ready q x.2
  exact mem_pair (List.mem_map.mpr ⟨(y.1,y.2.1,x.1),cells_mem _,rfl⟩) (List.mem_finRange _)

theorem posted_eq (hn : 0 < n) (ready : Ready s n v) (q : Bool) (t : Fin (a+1))
    (x : Fin (if q then c+a else b) × Mark s q n v)
    (y : Fin (if q then c else b+a) × Mark s q n v) :
    (child t.val q (posted ready q x).1 (posted ready q y).1 : K) *
        delta (posted ready q x).2 (posted ready q y).2 =
      (tape K a b c q).coeff t x.1 y.1 * delta x.2 y.2 := by
  have e : (delta x.2 y.2 : K) = delta (sendBack ready q x.2) (sendBack ready q y.2) := by
    have h : sendBack ready q x.2 = sendBack ready q y.2 ↔ x.2 = y.2 :=
      ⟨fun h => send_inj hn ready q h,congrArg _⟩
    simp [delta,h]
  rw [e]
  cases q with
  | false =>
    simp only [child,posted,delta,Prod.ext_iff,Fin.ext_iff,Bool.false_eq_true,ite_false]
    grind
  | true =>
    have h : (sendBack ready true x.2).2.1.val = (sendBack ready true y.2).2.1.val := by
      have hx : (sendBack ready true x.2).2.1.val < 1 := (sendBack ready true x.2).2.1.isLt
      have hy : (sendBack ready true y.2).2.1.val < 1 := (sendBack ready true y.2).2.1.isLt
      omega
    simp only [child,posted,delta,Prod.ext_iff,Fin.ext_iff,ite_true]
    grind

def offspring (K : Type u) [CommRing K] (s q : Bool) (n v a b c : Nat) :=
  (tape K a b c q).prod (pairTensor K (marks s q n v))

theorem offspring_nd (s q : Bool) (n v a b c : Nat) :
    (offspring K s q n v a b c).Distinct :=
  (tape_nd ..).prod (pair_nd (marks_nd ..))

noncomputable section
open scoped Classical

def finish (K : Type u) [CommRing K] (hn : 0 < n) (ready : Ready s n v)
    (a b c : Nat) (q : Bool) : Restriction
      ((leaf K (n+1) (p s n) a b c q).prod (index K v))
      (offspring K s q n v a b c) :=
  ⟨_,route_valid (B:=offspring K s q n v a b c)
    ((leaf_nd (n+1) (p s n) a b c q).prod (index_nd v))
    (fun t => (t.1,())) (posted ready q) (posted ready q)
    (fun _ _ => mem_pair (List.mem_finRange _) (by simp [index,pairTensor]))
    (fun _ _ => posted_mem _ _ _) (fun _ _ => posted_mem _ _ _)
    (fun t _ x _ y _ => posted_eq (b:=b) (c:=c) hn ready q t.1 x y)⟩

end
end ThinMatmul.PackedBranch.Parallel
