import AddressChartProbe

/-! Exact grades for an actual block, including both empty and
occupied physical rows. The same procedure accounts for the
address search, mixed-radix decoding, and the local scores. -/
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


variable [DecidableEq S] (a : Room u N) (o : LiveChart.Cut.Order u F)
    (mark : Marked (cfg n z) u.chunk q)
    (rows : Schedule (Carrier (h+1) r (A × First I u.kept F)))
    (p : Carrier (h+1) r (A × First I u.kept F) ↪ S)

def chartRow (c : ℕ) (i : S) : Bill (List Fraction) :=
  let t := describeRow a o mark rows p i
  let b := board h c t.out
  ⟨b.out,t.fee+b.fee⟩

theorem chartRow_eq [DecidableEq A] [DecidableEq (First I u.kept F)]
    (hm : 0 < m) (hn : 2 ≤ n)
    (ws : List (WindowData (E m) n r
      (LiveChart.points (LiveChart.layout o I z) ∘ Prod.snd : A × First I u.kept F → ℚ)))
    (pos : 0 < τ) (si : Schedule U) (sx : Schedule Y)
    (dst : Y ↪ S) (entry : U ↪ Carrier h r (A × First I u.kept F))
    (out : Y → Carrier h r (A × First I u.kept F))
    (wide : ChainRows.Prefix.Machine.width n ≤ Q) (i : S) :
    (chartRow a o mark rows p ws.length i).out.map Fraction.read =
      grades (printTape si sx rows p dst entry out (stamp hm h hn ws pos) wide) i := by
  simp only [chartRow,describeRow_eq]
  exact board_ok hm hn _ ws pos si sx rows p dst entry out wide i

def chartFee (N B : ℕ) :=
  B * (lookupFee N B + boardFee (maximum N N B))

theorem chartFee_poly {f g : ℕ → ℕ} (x : Poly f) (y : Poly g) :
    Poly (fun i => chartFee (f i) (g i)) := by
  have c := Poly.constant
  have v := ((c 2).mul x).mul (x.power 20)
  have look : Poly (fun i => lookupFee (f i) (g i)) :=
    ((((c 4).mul y).add (c 1)).add (LiveChart.Cost.layout_poly x)).add
      ((c 4).mul ((((c 4).mul x).add v).add (c 1)))
  exact y.mul (look.add (board_poly ((((y.add (x.power 31)).add
    ((c 4).mul x)).add ((c 8).mul (x.power 7))))))

theorem chartTable (all : Schedule S) (nd : rows.entries.Nodup)
    (sz : all.size ≤ B) (hh : h+1 ≤ N^31) (len : r ≤ 4*N) (num : c ≤ 8*N^7) :
    all.total (fun i => (chartRow a o mark rows p c i).fee) ≤ chartFee N B := by
  have room := (size_le all rows p nd).trans sz
  unfold chartFee
  refine (Schedule.total_le _ _ (k:=lookupFee N B+boardFee (maximum N N B)) ?_).trans
    (Nat.mul_le_mul_right _ sz)
  intro i
  simp only [chartRow,describeRow_eq]
  exact Nat.add_le_add (describeRow_le a o mark rows p i room len)
    (placed_charge all rows p _ i _ _
      (by unfold maximum;omega) (by unfold maximum;omega)
      (by unfold maximum;omega) (by unfold maximum;omega))

theorem actual_table (all : Schedule S) (space : 2^(n*d) ≤ N)
    (rs : Schedule (Carrier (radius n+1) r (A × First I u.kept F)))
    (nd : rs.entries.Nodup)
    (place : Carrier (radius n+1) r (A × First I u.kept F) ↪ S)
    (sz : all.size ≤ B) (len : r ≤ 4*d) (num : c ≤ 8*n^7) :
    all.total (fun i =>
      (chartRow (LiveChart.Cost.fit u mark space) o mark rs place c i).fee) ≤ chartFee N B := by
  have dn : n*d ≤ N := Nat.lt_two_pow_self.le.trans space
  have ns : n ≤ N := (LiveCap.Inventory.Meter.actual_sizes u mark space).1
  have ds : d ≤ N := (Nat.le_mul_of_pos_left _ (by have := u.hn;omega)).trans dn
  exact chartTable _ o mark rs place all nd sz
    ((capacity u.hn).trans (Nat.pow_le_pow_left ns _))
    (len.trans (Nat.mul_le_mul_left _ ds))
    (num.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ns _)))

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
