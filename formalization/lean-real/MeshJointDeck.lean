import MeshJointTable
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.JointTable
open SmoothOrders IntegralPlain Scale ShortListScale
variable {n d C A : ℕ} {s : Size}

variable (u : Itinerary s C A n d) (hn : 513≤n) (deck : Engine.Deck u hn)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def modulus := Engine.moduli n (Loan.trace u.ts)

def readDegree {m I x y k r P b v p : ℕ} {hm : 0<m}
    (l : Scale.Layers hm I x y k r P b v p) : ℕ :=
  charges l.ax + charges l.ay + charges l.az

def readDepth {m I x y k r P b v p : ℕ} {hm : 0<m}
    (l : Scale.Layers hm I x y k r P b v p) : ℕ :=
  l.ax.length + l.ay.length + l.az.length

def degree (i : choices n) : ℕ := readDegree (deck i)
def depth (i : choices n) : ℕ := readDepth (deck i)

def cells : List Cell :=
  (indices n).map (fun i => let l := deck i; (modulus u i, readDegree l, readDepth l))

theorem degree_eq (i : choices n) : degree u hn deck i = (deck i).supplied.1.exponent := rfl

theorem degree_cap (i : choices n) : degree u hn deck i ≤ expense d := (deck i).power

theorem cells_eq : cells u hn deck = table (modulus u) (degree u hn deck) (depth u hn deck) := rfl

theorem actual :
    run (cells u hn deck) =
      ((indices n).map (weights (B:=Engine.allowed C n d) (modulus u) (fun i => (deck i).supplied.1)),
        cost (modulus u) (degree u hn deck) (depth u hn deck)) :=
  JointTable.exact (modulus u) (degree u hn deck) (depth u hn deck)

theorem clears :
    (∑ i, ((modulus u i ^ degree u hn deck i : ℕ):ℤ) *
      weights (B:=Engine.allowed C n d) (modulus u) (fun j => (deck j).supplied.1) i) = 1 :=
  ((Engine.orders hn u.brief).2.2 (degree u hn deck) (expense d)
    (degree_cap u hn deck)).1

end ThinMatmul.Aspect.Mesh.JointTable
