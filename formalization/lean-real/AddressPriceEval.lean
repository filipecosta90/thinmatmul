import AddressPriceAtoms
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveCap.Inventory.Address
open PackedBranch (Job Layout Dots Shapes Plan Pooled Pools returned)
open PackedBranch.Parallel (Method Flow Relabel Frame)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank)
open BlockVariance (Move)
open ReaderSwap (Digit)
open Cascade.Compile (Poly)
variable {m s n k d N p b c : ℕ} {hm : 0 < m} {j : Job} {a : RunClock.Config}
  {u : Method (K hm) j} {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


namespace Code

/-- Build the equivalence from the syntax, in both directions. The price is
for one call inclusive of initialising its short tables. Weakening changes
the certified bound without affecting either computed component. -/
def run : {X Y : Type} → {e : X ≃ Y} → {p : ℕ} → Code e p → (X ≃ Y) × ℕ
  | _,_,_,_, .id X => (Equiv.refl X,1)
  | _,_,_,_, .cast h => (Equiv.cast h,1)
  | _,_,_,_, .fin h => (finCongr h,1)
  | _,_,_,_, .swap X Y => (Equiv.prodComm X Y,1)
  | _,_,_,_, .assoc X Y Z => (Equiv.prodAssoc X Y Z,1)
  | _,_,_,_, .axes _ _ _ _ => (shiftAxes,1)
  | _,_,_,_, .shifted _ _ _ _ => (shiftResult,1)
  | _,_,_,_, .store X Y Z W U => (stash X Y Z W U,1)
  | _,_,_,_, .unit s => ((Numeral.deck s []).code,1)
  | _,_,_,_, .split b c => (combine (b:=b) (c:=c),4)
  | _,_,_,_, .move t => ((Numeral.move t).code,plainSteps t.rows.entries.length)
  | _,_,_,_, .old u w => (live u w,reserveSteps u.second u.pos w)
  | _,_,_,_, .new u q w => (spent u q w,markSteps u.second q u.pos w)
  | _,_,_,_, .initial s n k es => (pop (n:=n) (s:=s) (k:=k) (es:=es),cells s)
  | _,_,_,_, .renew s n k es X w =>
    (bankShift (X:=X) (w:=w) k (pop (n:=n) (es:=es)),cells s)
  | _,_,_,_, .peel s n k es r => (slot (s:=s) (n:=n) (k:=k) (es:=es) r,cells s)
  | _,_,_,_, @Code.incoming _ s _ _ X l u w => (prepare X l u w,cells s)
  | _,_,_,_, @Code.outgoing _ s _ _ X l u w h => (release X l u w h,cells s)
  | _,_,_,_, .symm a =>
    let b := run a
    (b.1.symm,b.2)
  | _,_,_,_, .seq a b =>
    let v := run a
    let w := run b
    (v.1.trans w.1,v.2+w.2+1)
  | _,_,_,_, .both a b =>
    let v := run a
    let w := run b
    (Equiv.prodCongr v.1 w.1,v.2+w.2+1)
  | _,_,_,_, @Code.array s X w _ _ g =>
    let v := fun i => run (g i)
    (tuple s (Z:=X) (w:=w) (fun i => (v i).1), (List.ofFn fun i => (v i).2).sum + 8*(s+1))
  | _,_,_,_, .weaken a _ => run a

variable {f : X ≃ Y}

theorem correct (a : Code f p) : (run a).1 = f ∧ (run a).2 ≤ p := by
  induction a with
  | move t => exact ⟨rfl,move_bound t⟩
  | old u w => exact ⟨rfl,reserve_bound u w⟩
  | new u q w => exact ⟨rfl,marks_bound u q w⟩
  | symm a ih => exact ⟨congrArg Equiv.symm ih.1,ih.2⟩
  | seq a b ih jh =>
    simp only [run,ih.1,jh.1,true_and]
    exact Nat.add_le_add_right (Nat.add_le_add ih.2 jh.2) _
  | both a b ih jh =>
    simp only [run,ih.1,jh.1,true_and]
    exact Nat.add_le_add_right (Nat.add_le_add ih.2 jh.2) _
  | @array s X w e c g ih =>
    rw [run]
    constructor
    · exact congrArg (tuple s (Z:=X) (w:=w)) (funext fun i => (ih i).1)
    · have total : (List.ofFn fun i => (run (g i)).2).sum ≤ s*c := by
        refine (List.sum_le_length_nsmul _ c (fun k hk => ?_)).trans ?_
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
          exact (ih i).2
        rw [List.length_ofFn,smul_eq_mul]
      dsimp only
      unfold row
      rw [Nat.mul_add (s+1) c 8,Nat.succ_mul s c,mul_comm (s+1) 8]
      omega
  | weaken a h ih => exact ⟨ih.1,ih.2.trans h⟩
  | _ => exact ⟨rfl,le_rfl⟩

end Code

end ThinMatmul.LiveCap.Inventory.Address
