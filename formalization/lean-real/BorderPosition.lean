import BorderBlock
import BorderPartition

/-! Insert a local split into any of the three positions, leaving the
other two dots and their convolution coordinates intact. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {A B D E : Tensor K}

theorem Deg.spin (h : Deg A (B.sum D)) : Deg A.cycle (B.cycle.sum D.cycle) := by
  refine h.cycle.trans (Deg.select id id id ?_)
  rintro (_|_) (_|_) (_|_) <;> rfl

def face (i : Fin 3) (A : Tensor K) : Tensor K :=
  if i = 0 then A else if i = 1 then A.cycle.cycle else A.cycle

theorem Deg.look (f : Deg A B) (i : Fin 3) : Deg (face i A) (face i B) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact f
  · exact f.cycle.cycle
  · exact f.cycle

theorem Deg.move {B' D' : Tensor K} (f : Deg (A.prod E) ((B.prod B').sum (D.prod D'))) (i : Fin 3) :
    Deg ((face i A).prod (face i E))
      (((face i B).prod (face i B')).sum ((face i D).prod (face i D'))) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact f
  · exact f.spin.spin
  · exact f.spin

def space (A : Tensor K) (V : Fin 3 → Tensor K) :=
  ((A.prod (V 0)).prod (V 1)).prod (V 2)

theorem place {i : Fin 3} {U V W : Fin 3 → Tensor K}
    (f : Deg (A.prod (U i)) ((B.prod (V i)).sum (D.prod (W i))))
    (v : ∀ j, j ≠ i → V j = U j) (w : ∀ j, j ≠ i → W j = U j) :
    Deg (space A U) ((space B V).sum (space D W)) := by
  unfold space
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [v 1 (by decide),v 2 (by decide),w 1 (by decide),w 2 (by decide)]
    exact (f.branch _).branch _
  · rw [v 0 (by decide),v 2 (by decide),w 0 (by decide),w 2 (by decide)]
    have m := (Deg.exchange A (U 0) (U 1)).trans ((f.branch (U 0)).trans
      (Deg.sum (Deg.exchange ..) (Deg.exchange ..)))
    exact m.branch _
  · rw [v 0 (by decide),v 1 (by decide),w 0 (by decide),w 1 (by decide)]
    have s (M N : Tensor K) := ((Deg.exchange M N (U 0)).keep (U 1)).trans
      (Deg.exchange ..)
    exact (Deg.exchange ..).trans (((Deg.exchange ..).keep _).trans
      (((f.branch (U 0)).branch (U 1)).trans (Deg.sum (s _ _) (s _ _))))

def banks (K : Type u) [Field K] (V H L : Box) (i : Fin 3) :=
  face i (packet K (V i) (H i) (L i))

def staged (A : Tensor K) (V H L : Box) := space A (banks K V H L)

namespace Node
def paid (a : Node) (p : ℕ) (V : Box) (b : Bool) (i : Fin 3) :=
  if i = a.held then (if b then 1 else p+1) * (V i / p) else V i
end Node

/-- A numerical move. In the unrotated view a+1 is the held input
length. The incoming reader length is b+r. -/
structure Move where
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  p : ℕ
  sw : Bool
  size : (p+1)*r = b+c+a

namespace Move
variable (m : Move)
def before (K : Type u) [Field K] (i : Fin 3) :=
  face i (turn m.sw (plain K m.a (m.b+m.r)))
def after (K : Type u) [Field K] (i : Fin 3) (b : Bool) :=
  face i (turn (if b then !m.sw else m.sw) (plain K m.a (if b then m.c else m.b)))

theorem step (K : Type u) [Field K] (a : Node) (V H L : Box) :
    Deg (staged (m.before K a.held) V H L)
      ((staged (m.after K a.held false) (a.paid (m.p+1) V false) (a.size H false) L).sum
       (staged (m.after K a.held true) (a.paid (m.p+1) V true) (a.size H true) L)) := by
  apply place (i:=a.held)
  · have f := (packet_split K m.sw m.size (V a.held) (a.cut H)
      (H a.held - a.cut H) (L a.held)).move a.held
    rw [Nat.add_sub_cancel' (a.fits H)] at f
    simpa only [banks,before,after,Node.paid,Node.size,Bool.false_eq_true,ite_false,
      ite_true] using f
  · intro j h
    simp [banks,Node.paid,Node.size,h]
  · intro j h
    simp [banks,Node.paid,Node.size,h]
end Move
end ThinMatmul.Border
