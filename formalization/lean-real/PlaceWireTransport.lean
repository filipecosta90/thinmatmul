import PlaceWirePoolLedger

/-! Exact X-side sizes passed from one ticket to the next. The
spectator list uses the split's passive shapes and the integer
quotients of the incoming dots. We use the third pool invoice to
cover producing the shared initial divisor. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 6200
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
open PackedBranch (Job Group Shapes batches config Dots)
open PackedFourier (Ticket loan Chain trace roll pay)
open GroupSize (xs Positive)
open MultiState (Split Shape schedule)
open SingleRun (issued Three)
open Pool (runLeg runLeg_eq)
variable {n d W a k I x y : ℕ} {bs : List (List Job)}
  {π : Split (2*d) a k} {E : Shapes k} {F G : Shapes a}

structure Header where
  copies : ℕ
  x : ℕ
  y : ℕ

def input (i : ℕ) (v : Dots) : Header := ⟨i,v 2,v 1⟩

def tableSize (E : Shapes k) (x y : ℕ) : Invoice ℕ :=
  let q := prepare 1 x y (Shape.x ∘ E)
  ⟨q.value.length,q.bits⟩

def passive (n : ℕ) (t : Ticket) (E : Shapes k) (x y : ℕ) :=
  let e := SingleRun.loan 29 n*t.size
  let h := (Pool.power 2 e).value
  tableSize E (x/h) (y/h)

theorem asTable (n : ℕ) (t : Ticket) (E : Shapes k) (V : Dots) :
    passive n t E (V 2) (V 1) =
      tableSize E (V 2 / loan t.size n 2) (V 1 / loan t.size n 1) := by
  simp only [passive,Pool.power_eq,loan,SingleRun.loan_eq]

theorem passive_eq (n : ℕ) (t : Ticket) (E : Shapes k) (V : Dots) :
    (passive n t E (V 2) (V 1)).value = (spectators t.size n V E).length := by
  rw [asTable n t E V]
  simp only [tableSize,prepare_eq]
  rfl

def next (n : ℕ) (t : Ticket) (E : Shapes k) (b : Header) :
    Invoice (ℕ × Header) :=
  let q := passive n t E b.x b.y
  let r := runLeg n t 2
  let s := runLeg n t 1
  let e := SingleRun.loan 29 n*t.size
  let h := (Pool.power 2 e).value
  let l := form n b.copies q.value r.value s.value (batches t.blocks)
  let a := l.value.2.2.2.1
  let c := l.value.2.2.2.2
  ⟨(q.value,⟨l.value.2.2.1,b.x/h*a,b.y/h*c⟩),
    q.bits+Pool.ticketCharge n t+l.bits+
      96*(b.x+b.y+a+c+q.value+8)^2⟩

theorem next_eq (n : ℕ) (t : Ticket) (E : Shapes k) (I : ℕ) (V : Dots) :
    (next n t E (input I V)).value =
      ((spectators t.size n V E).length,input (issued n I (batches t.blocks)) (pay n V t)) := by
  obtain ⟨a,bs⟩ := t
  simp only [next,input,passive_eq n ⟨a,bs⟩ E V,runLeg_eq,form_eq,Pool.power_eq,pay,PackedBranch.times,
    PackedFourier.leftover,loan,SingleRun.loan_eq]
  rfl

theorem incident {s : ℕ} {f : Fin s → ℕ}
    (p : 0 < (schedule I x y f).length) (h : (schedule I x y f).length ≤ W) :
    x ≤ W ∧ y ≤ W := by
  simp only [schedule,PackedDigit.cross_length,List.length_finRange] at p h
  obtain ⟨_,⟨p,h⟩⟩ := split_le p h
  obtain ⟨⟨_,a⟩,⟨p,h⟩⟩ := split_le p h
  exact ⟨a,(split_le p h).1.2⟩

theorem right_size (π : Split (2*d) a k) : k ≤ 2*d := by
  let f := fun i : Fin k => π.pos (.inr i)
  have inj : Function.Injective f := by
    intro i j h
    have eq := congrArg π.read h
    simpa only [f,π.at_pos,Sum.inr.injEq] using eq
  simpa using Fintype.card_le_of_injective f inj

def allowance (W : ℕ) := prepareFee (2*W^5) W + 96*(W+W+W+W+W+8)^2

private theorem add_fee {a b c d p q : ℕ} (ha : a ≤ p) (hd : d ≤ q) :
    a+b+c+d ≤ p+q+b+c := by omega

private theorem size_fee {a b c d e : ℕ} (ha : a ≤ W) (hb : b ≤ W) (hc : c ≤ W)
    (hd : d ≤ W) (he : e ≤ W) :
    96*(a+b+c+d+e+8)^2 ≤ 96*(W+W+W+W+W+8)^2 := by gcongr

theorem final_eq (n a : ℕ) (bs : List (List Job)) (i : Fin 3) :
    tailDots n a bs i *
      (PackedRestriction.box (SingleRun.right n (batches bs) i) (arity n (batches bs))).length =
    SingleRun.returned a n bs i := rfl

theorem next_bill (n I : ℕ) (V : Dots) (a : ℕ) (bs : List (List Job)) (E : Shapes k) :
    (next n ⟨a,bs⟩ E (input I V)).bits =
    (passive n ⟨a,bs⟩ E (V 2) (V 1)).bits + Pool.ticketCharge n ⟨a,bs⟩ +
      laneFee n I V E bs a + 96*(V 2 + V 1 + SingleRun.returned a n bs 2 +
      SingleRun.returned a n bs 1 + (spectators a n V E).length+8)^2 := by
  simp only [next,input,passive_eq n ⟨a,bs⟩ E V,runLeg_eq,form_eq,laneFee,final_eq]
  have e := congrArg (fun u => (form n I u (tailDots n a bs 2) (tailDots n a bs 1)
    (batches bs)).bits) (passive_eq n ⟨a,bs⟩ E V)
  exact congrArg₂ Nat.add (congrArg₂ Nat.add rfl e) rfl

theorem passive_le {V : Dots} (sz : k ≤ 2*W^5)
    (ok : 0 < (spectators a n V E).length)
    (ok' : (spectators a n V E).length ≤ W) :
    (passive n ⟨a,bs⟩ E (V 2) (V 1)).bits ≤ prepareFee (2*W^5) W := by
  rw [asTable n ⟨a,bs⟩ E V]
  have p := prepare_le ok ok'
  exact p.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 3)) 4)

theorem final_le (p : 0 < (endRows n I bs G).length) (h : (endRows n I bs G).length ≤ W) :
    SingleRun.returned a n bs 2 ≤ W ∧ SingleRun.returned a n bs 1 ≤ W := by
  rw [end_length] at p h
  exact incident p h

theorem extra_le {V : Dots} (hn : n ≤ W) (hd : d ≤ n^5)
    (before : 0 < (xs (config I V (π.join F E))).length ∧
      (xs (config I V (π.join F E))).length ≤ W)
    (after : 0 < (xs (config (issued n I (batches bs))
      (pay n V ⟨a,bs⟩) (π.join G E))).length ∧
      (xs (config (issued n I (batches bs)) (pay n V ⟨a,bs⟩) (π.join G E))).length ≤ W) :
    (next n ⟨a,bs⟩ E (input I V)).bits ≤ allowance W + Pool.ticketCharge n ⟨a,bs⟩ +
      laneFee n I V E bs a := by
  rw [← atEnd (n:=n) π I V bs G E] at after
  obtain ⟨⟨p,h⟩,⟨pu,hu⟩⟩ := split_le after.1 after.2
  have r := (right_size π).trans (Nat.mul_le_mul_left 2 (hd.trans (Nat.pow_le_pow_left hn 5)))
  have m := incident before.1 before.2
  have g := final_le p h
  have kk := passive_le (bs:=bs) r pu hu
  rw [next_bill]
  exact add_fee kk (size_fee m.1 m.2 g.1 g.2 hu)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
