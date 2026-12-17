import PlaceWirePoolProduct
import ClockGroup

/-! The numerator and denominator are bounded before division,
including on the last rounded return. Only the new integer dot count
is passed to the next block. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool
open PackedBranch (Job inputs outputs finalDots batches)
open LiveCap.Computed (returnedDims dims_eq)
variable {A P H W S V : ℕ} {l : List Job} {bs : List (List Job)}

def floorPrice (H x f g : ℕ) :=
  128*(H.log2+x.log2+f.log2+g.log2+16)^2

def block (i : Fin 3) (H x : ℕ) (l : List Job) : Invoice ℕ :=
  let p := factorsAt i l
  let f := p.value.1
  let g := p.value.2
  ⟨(H-1)*(x*g)/(H*f),p.bits+floorPrice H x f g⟩

theorem block_eq (i : Fin 3) (H : ℕ) (x : PackedBranch.Dots) (l : List Job) :
    (block i H (x i) l).value = PackedBranch.returned l H x i := by
  rw [← dims_eq]
  simp only [block,factorsAt_eq];rfl

def cost (W : ℕ) := unitPrice W+128*(W+W+W+W+16)^2+4

theorem before_division (i : Fin 3) (h : Narrow P l) (v : V ≤ 2^A) (H : ℕ) :
    (H-1)*(V*outputs l i) ≤ 2^(A+H+P*digits l) ∧
    H*inputs l i ≤ 2^(A+H+P*digits l) := by
  have e := factors_bound i h
  rw [factorsAt_eq] at e
  have f : H ≤ 2^H := Nat.lt_two_pow_self.le
  have g : H-1 ≤ 2^H := (Nat.sub_le ..).trans f
  rw [pow_add,pow_add]
  exact ⟨(Nat.mul_le_mul g (Nat.mul_le_mul v e.2)).trans_eq (by ac_rfl),
    Nat.mul_le_mul (f.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) e.1⟩

theorem block_ok (i : Fin 3) (h : Narrow P l) (hs : digits l ≤ S)
    (v : V ≤ 2^A) (big : P+P*S+S ≤ W) (space : A+H ≤ W) :
    (block i H V l).value ≤ 2^(A+H+P*digits l) ∧
    (block i H V l).bits ≤ (2*digits l + 5*l.length + 1)*cost W := by
  constructor
  · simp only [block,factorsAt_eq]
    exact (Nat.div_le_self _ _).trans (before_division i h v H).1
  have a := factor_cost i h hs big
  have e := factors_bound i h
  have c := (Nat.mul_le_mul_left P hs).trans (show P*S ≤ W by omega)
  have u := (log_le e.1).trans c
  have r := (log_le e.2).trans c
  have t := (log_le v).trans (show A ≤ W by omega)
  have z := (Nat.log2_le_self H).trans (show H ≤ W by omega)
  have x : floorPrice H V (factorsAt i l).value.1 (factorsAt i l).value.2 ≤
      128*(W+W+W+W+16)^2 := by unfold floorPrice;gcongr
  have y := Nat.mul_le_mul_left (2*digits l+5*l.length)
    (show unitPrice W ≤ cost W by unfold cost; omega)
  have w : 128*(W+W+W+W+16)^2 + 4 ≤ cost W := by unfold cost;omega
  rw [Nat.succ_mul (2*digits l + 5*l.length)]
  exact (Nat.add_le_add a x).trans (by omega)

def travel (i : Fin 3) (H : ℕ) : List (List Job) → ℕ → Invoice ℕ
  | [],v => ⟨v,4⟩
  | l::bs,v =>
    let p := block i H v l
    let q := travel i H bs p.value
    ⟨q.value,p.bits+q.bits⟩

theorem travel_eq (i : Fin 3) (H : ℕ) (bs : List (List Job)) (V : PackedBranch.Dots) :
    (travel i H bs (V i)).value = finalDots H bs V i := by
  induction bs generalizing V with
  | nil => rfl
  | cons l bs ih => simp only [travel,block_eq,ih,finalDots]

def Ready (P : ℕ) (bs : List (List Job)) := ∀ l ∈ bs, Narrow P l

theorem travel_cost (i : Fin 3) (ok : Ready P bs) (hs : mass (batches bs) ≤ S)
    (v : V ≤ 2^A) (big : P+P*S+S ≤ W)
    (space : A + H*bs.length + P*mass (batches bs) ≤ W) :
    (travel i H bs V).bits ≤
      4+(2*mass (batches bs)+5*(batches bs).length+bs.length)*cost W := by
  induction bs generalizing V A with
  | nil => simp [travel,batches,mass]
  | cons l bs ih =>
    have h : batches (l::bs) = l.map Job.batch ++ batches bs := by simp [batches]
    have e : mass (batches (l::bs)) = digits l + mass (batches bs) := by
      rw [h];simp [mass,digits]
    rw [e,List.length_cons,Nat.mul_succ,Nat.mul_add P] at space
    rw [e] at hs ⊢
    have a := block_ok i (ok l List.mem_cons_self) (show digits l ≤ S by omega)
      v big (show A+H ≤ W by omega)
    have b := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) (by omega) a.1 (by omega)
    rw [h,List.length_append,List.length_map,List.length_cons]
    rw [show (2*(digits l+mass (batches bs))+5*(l.length+(batches bs).length)+(bs.length+1))*cost W =
        (2*digits l+5*l.length+1)*cost W +
        (2*mass (batches bs)+5*(batches bs).length+bs.length)*cost W by ring]
    rw [travel]
    exact (Nat.add_le_add a.2 b).trans_eq (by ac_rfl)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool
