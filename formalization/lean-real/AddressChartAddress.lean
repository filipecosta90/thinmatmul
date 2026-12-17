import AddressChartBuild
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance
open SpareCopies ReaderPolicy WindowPower
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Space
open PackedBranch (Job Dots Shapes Plan)
open LiveCap (Site Marked)
open LiveChart (First)
open Adaptive (cfg)
open Cascade.Compile (Poly)
open LiveChart.Cost (Room layoutFee)
variable {n d s N I m r h c B τ Q : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}
    {X Y U S A T : Type}

open ChainRows.Prefix (Cells)
open ColumnX (padded)
variable {xs : List X}

/-- Encode a tuple of spare digits, accumulating the suffix radix.
Each stage charges the radix update, multiply-add and projections. -/
def ordinal (h : ℕ) : (r : ℕ) → addresses h r → Bill (Fin (h^r))
  | 0 => by
    rw [pow_zero]
    exact fun _ => ⟨0,1⟩
  | k+1 => by
    rw [addresses,pow_succ']
    exact fun x =>
      let a := ordinal h k x.2
      ⟨finProdFinEquiv (x.1,a.out),a.fee+8⟩

private theorem cast_rule {A : Type} {u v : ℕ} (e : u = v)
    (f : A → Bill (Fin v)) (g : A ≃ Fin v) (d : ℕ) (i : A)
    (ok : (f i).out = g i ∧ (f i).fee = d) :
    ((congrArg (fun l => A → Bill (Fin l)) e).mpr f i).out =
      ((congrArg (fun l => A ≃ Fin l) e).mpr g i) ∧
    ((congrArg (fun l => A → Bill (Fin l)) e).mpr f i).fee = d := by
  subst u; exact ok

theorem ordinal_ok (h r : ℕ) (i : addresses h r) :
    (ordinal h r i).out = ChainRows.Prefix.Machine.Space.address h r i ∧
    (ordinal h r i).fee = 1+8*r := by
  induction r with
  | zero =>
    rw [ordinal,ChainRows.Prefix.Machine.Space.address]
    refine cast_rule (A:=Unit) (pow_zero h) _ _ _ i ?_
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [ordinal,ChainRows.Prefix.Machine.Space.address]
    refine cast_rule (A:=Fin h × addresses h k) (pow_succ' h k) _ _ _ i ?_
    simp [ih,Nat.mul_add,Nat.add_assoc]
    rfl

abbrev ChartSlot (n d r : ℕ) (A : Type) (xs : List X) :=
  Carrier (radius n+1) r (Board n d r A xs)

def number (hr : r ≤ reserve n d) (x : ChartSlot n d r A xs) :
    Bill (Cells (padded n d) A xs) :=
  let y := ordinal (radius n+1) r x.1
  ⟨(Fin.castLE (ChainRows.Prefix.Machine.Space.capacity hr)
      (finProdFinEquiv (x.2.1.1,y.out)),x.2.1.2,x.2.2),y.fee+8⟩

theorem number_ok (hr : r ≤ reserve n d) (x : ChartSlot n d r A xs) :
    (number hr x).out = ChainRows.Prefix.Machine.Space.fit hr x ∧
    (number hr x).fee = 9+8*r := by
  simp only [number,ChainRows.Prefix.Machine.Space.fit,
    (ordinal_ok (radius n+1) r x.1).1,(ordinal_ok (radius n+1) r x.1).2]
  exact ⟨rfl,by omega⟩

theorem number_table (all : Schedule S) (hr : r ≤ reserve n d)
    (src : Schedule (ChartSlot n d r A xs)) (nd : src.entries.Nodup)
    (emb : Cells (padded n d) A xs ↪ S) :
    (∀ i, emb (number hr i).out = ((ChainRows.Prefix.Machine.Space.fit hr).trans emb) i) ∧
    src.total (fun i => (number hr i).fee+1) ≤ all.size*(10+8*r) := by
  refine ⟨fun i => congrArg emb (number_ok hr i).1, ?_⟩
  refine (Schedule.total_le _ _ (k:=10+8*r) ?_).trans
    (Nat.mul_le_mul_right _ (size_le all src ((ChainRows.Prefix.Machine.Space.fit hr).trans emb) nd))
  intro i
  rw [(number_ok hr i).2]
  omega

theorem number_bounded (all : Schedule S) (hr : r ≤ reserve n d)
    (src : Schedule (ChartSlot n d r A xs)) (nd : src.entries.Nodup)
    (emb : Cells (padded n d) A xs ↪ S)
    (space : 2^(n*d) ≤ N) (hn : 513 ≤ n) (short : r ≤ 4*d) (sz : all.size ≤ B) :
    src.total (fun i => (number hr i).fee+1) ≤ chartFee N B := by
  have dn : d ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < n by omega)).trans
    (Nat.lt_two_pow_self.le.trans space)
  have h := Nat.mul_le_mul_left (2*N) (show 12 ≤ LiveChart.Cost.pieceFee N by
    unfold LiveChart.Cost.pieceFee; omega)
  apply (number_table all hr src nd emb).2.trans
  apply Nat.mul_le_mul sz
  unfold lookupFee LiveChart.Cost.layoutFee
  omega
end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
