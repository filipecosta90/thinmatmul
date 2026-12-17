import RamOrders
import RamFactory

/-! A successful tape deployment is charged only once, before
replication into the requested grouped product. -/
namespace ThinMatmul.WordRAM.Orders
open PackedRam (lanes lanes_pos blocks blocks_bounds)
variable {A B γ : ℝ} {d e f h t N D G k C W : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)} {gen : Backend}

theorem quoted (o : Orders A B γ d e f h t N D G) (s : ℕ) :
    Quoted (request d e f (lanes h s) t D) :=
  o.quote _ (lanes_pos ..) (small_groups o.win.hh _)

theorem produce (o : Orders A B γ d e f h t N D G) (valid : Valid l)
    (hs : 0 < lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h)
    (cap : capacity h C ≤ W)
    (active : gen.Meets (request d e f (lanes h (lengthBits 0 l)) t D)) :
    Produced gen.issue valid W h C D t d e f 1
      (factoryRate t C D 1 * blocks (d*f*lengthBits 0 l) h) := by
  obtain ⟨u,found,ok,small⟩ := active
  let q := request d e f (lanes h (lengthBits 0 l)) t D
  have issued : gen.issue q.a q.b q.c q.limit = some (machine u.P) := by
    rw [Backend.issue,found]
    exact u.loaded
  rw [Named.width,max_le_iff] at small
  have ra := root_ok o.hd o.power
  have rb := root_ok o.he o.power
  have rc := root_ok (Nat.pos_of_mul_pos_right
    (o.hf.trans_le (blocks_bounds f (lanes_pos h (lengthBits 0 l))).1)) o.power
  have pos {n a : ℕ} (r : PackedRam.RoundedRoot n t a) : 0 < a := by
    by_contra! fail
    have eq := r.1
    rw [Nat.eq_zero_of_le_zero fail,zero_pow o.power.ne'] at eq
    exact (Nat.not_lt_zero _) (r.2.trans_le eq)
  obtain ⟨v,hit,valid',cheap,cost,value⟩ :=
    estimate_at (s:=gen.issue) (D:=D) ⟨_,issued,ok,small.1⟩ valid o.power o.win.hh o.win.budget o.win.long
      hs fit cap o.short (pos ra) (pos rc) ra rb rc small.2 1
  refine ⟨⟨v,hit,valid',cheap,cost⟩,?_⟩
  intro op x y g
  rw [executeBy,hit]
  exact value ..

open Last

theorem produce_last (o : Orders 1 1 γ d e d h t N D G) (few : e*h*h ≤ d)
    (valid : Valid l) (hs : 0 < lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h)
    (cap : capacity h C ≤ W)
    (active : gen.Meets (request d e d (lanes h (lengthBits 0 l)) t D).transposed) :
    Last.Made gen.issue valid W h C D t d e 1
      (Last.price t C D 1 * blocks (d*d*lengthBits 0 l) h) := by
  let g := lanes h (lengthBits 0 l)
  have hg := lanes_pos h (lengthBits 0 l)
  let a := root d t
  let b := root e t
  let c := root (blocks d g) t
  obtain ⟨u,done,ok,small⟩ := active
  let P : Straight.MM a c b := u.P
  have hit : gen.issue a c b (D*(a*c)) = some (machine P) := by
    change gen a c b (D*(a*c)) = some u at done
    rw [Backend.issue,done];exact u.loaded
  have wd : (machine P).width a b c ≤ D*(a*c) := by
    change u.emit.width a c b ≤ D*(a*c) at small
    rw [u.emitted] at small
    change (machine P).width a c b ≤ D*(a*c) at small
    simp only [Program.width,area,max_le_iff,mul_comm c b] at small ⊢
    tauto
  have ra := root_ok o.hd o.power
  have rb := root_ok o.he o.power
  have rc := root_ok (Nat.pos_of_mul_pos_right (o.hf.trans_le (blocks_bounds d hg).1)) o.power
  have pos {n a : ℕ} (r : PackedRam.RoundedRoot n t a) : 0 < a := by
    by_contra! fail
    have eq := r.1
    rw [Nat.eq_zero_of_le_zero fail,zero_pow o.power.ne'] at eq
    exact (Nat.not_lt_zero _) (r.2.trans_le eq)
  have ha : 0 < a := pos ra
  have hb : 0 < b := pos rb
  have hc : 0 < c := pos rc
  obtain ⟨v,built,fast,correct⟩ := makeChip_ok valid o.win.hh hs fit cap
  let kit : Kit C := ⟨a,b,c,machine P,v⟩
  have made : build (permute gen.issue) valid W h C D t d e d = some kit := by
    unfold a b c g at hit
    simp only [build,template,permute,hit,built]
    rfl
  refine ⟨⟨kit,made,machine_fits _,fast,?_⟩,?_⟩
  · intro z hz
    have gl : g ≤ h := small_groups o.win.hh _
    have excess := moves_bound hg ((Nat.mul_le_mul (Nat.mul_le_mul_left e gl) gl).trans few)
    have groups := PackedRam.total_groups d o.win.hh hs fit
      (o.win.long.trans (Nat.le_mul_of_pos_right d hs))
    have init := Nat.add_le_add hz (root_time o.power ha hc ra rb rc (root_le o.short ra rb))
    dsimp only [kit] at init
    rw [← add_mul] at init
    rw [elapsed,clock,elapsed_swap,← add_assoc,← add_assoc,Last.price,rateLast,mul_assoc _ 4]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ groups)
    rw [add_mul,mul_assoc (128+_)]
    exact Nat.add_le_add (raised_time o.win.hh o.win.budget hs fit ha hc ra rc fast wd init le_rfl)
      (Nat.mul_le_mul (chip_slot fast) excess)
  · intro op x y g
    rw [contractBy,made]
    exact contraction_correct op correct hs hg ha hb P ok t ra.1 rc.1 rb.1 x y

end ThinMatmul.WordRAM.Orders
