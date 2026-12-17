import RawEncoderGraph
import RawRepairPick

/-! Assemble the encoder from a finite pair of edge lists at every
recursion level. The common middle block is built just once. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace ThinMatmul.RawPort.Repair.Encoder
open PacketRecovery RecursivePacket RecursivePacket.Compile
variable {I J O P R : Type} {s t p q k L M : ℕ}

variable {w n : ℕ}

def Tables : {w : ℕ} → Code w → Type
  | _, .one => Unit
  | _, @Code.join j c A B _ _ =>
    Rows A (List.finRange j) × Tables c × Rows B (List.finRange (2*j))

def gather : {w : ℕ} → (c : Code w) → Tables c
  | _, .one => ()
  | _, @Code.join j c A B _ _ =>
    (⟨(List.finRange j).map A,rfl⟩,gather c,⟨(List.finRange (2*j)).map B,rfl⟩)

def slots (i : Fin (4*(2*n))) :
    Read (RecursivePacket.positions n i) (128*(n+1)) := by
  unfold RecursivePacket.positions stitch
  if h : i.val < 2*n then
    rw [dite_eq_left h]
    exact ⟨(.inl ⟨i.val,h⟩,16*(8*n+1)),rfl,by dsimp only;omega⟩
  else
    rw [dite_eq_right h]
    if e : i.val < 6*n then
      rw [dite_eq_left e]
      exact ⟨(.inr (.inl ⟨i.val-2*n,by omega⟩),16*(8*n+1)),rfl,by dsimp only;omega⟩
    else
      rw [dite_eq_right e]
      exact ⟨(.inr (.inr ⟨i.val-6*n,by omega⟩),16*(8*n+1)),rfl,by dsimp only;omega⟩

theorem code_pos (c : Code w) : 0 < w := by
  induction c with
  | one => decide
  | join => omega

def frame (M : ℕ) := (512*M+16)*tick M

theorem frame_floor (M : ℕ) : 16 ≤ frame M := by
  have g : tick M ≤ frame M := Nat.le_mul_of_pos_left _ (by omega)
  have := enough M
  omega

theorem frame_margin {l r : ℕ} (a : 0 < n) (_b : n ≤ M)
    (u : l ≤ 100*M+1) (v : r ≤ 100*M+1) :
    l*tick M+n*frame M+r*tick M+4*tick M ≤ 2*n*frame M := by
  have space := Nat.mul_le_mul_right (tick M) (show l+r+4 ≤ 512*M+16 by omega)
  rw [Nat.add_mul (l+r) 4,Nat.add_mul l r] at space
  have g : frame M ≤ n*frame M := Nat.le_mul_of_pos_left _ a
  change _ ≤ frame M at space
  rw [two_mul,Nat.add_mul]
  omega

def materialize {w : ℕ} (c : Code w) (v : Tables c) (small : w ≤ M) :
    Engine c.compile (w*frame M) := by
  match w,c with
  | _, .one =>
    rw [Code.compile,one_mul]
    exact (Engine.emit _ (fun _ => (Read.ret (some 0)).spend 2)).widen
      (Nat.le_trans (by decide : 1+2+8 ≤ 16) (frame_floor M))
  | _, @Code.join j child A B ha hb =>
    rw [Code.compile]
    rw [Tables] at v
    have ea : edges A (List.finRange j) ≤ 16*(2*j) := ha.edges
    have eb : edges B (List.finRange (2*j)) ≤ 16*(2*(2*j)) := hb.edges
    let a := graphCode A (List.finRange j) v.1 (M:=M) (by omega) (by omega)
    let b := graphCode B (List.finRange (2*j)) v.2.2 (M:=M) (by omega) small
    let g := materialize child v.2.1 (by omega)
    let yz := (a.thenRun g).thenRun b.tapped
    refine (yz.tapped.wired (RecursivePacket.positions j) slots).widen ?_
    let X := graph A (List.finRange j)
    let Z := graph B (List.finRange (2*j))
    have ax : X.cost ≤ edges A (List.finRange j) := graph_cost _ _
    have bz : Z.cost ≤ edges B (List.finRange (2*j)) := graph_cost _ _
    have cg := child.compile_cost.trans child.additions_le
    have cy := seq_cost X child.compile
    have cz := tap_cost Z
    have c' := seq_cost (Compile.seq X child.compile) (tap Z)
    have ct := tap_cost (Compile.seq (Compile.seq X child.compile) (tap Z))
    dsimp only [X,Z] at ax bz cy cz c' ct
    have big := enough M
    have left : 2*(List.finRange j).length+edges A (List.finRange j)+1 ≤ 100*M+1 :=
      by rw [List.length_finRange];omega
    have right : 2*(List.finRange (2*j)).length+edges B (List.finRange (2*j))+1 ≤ 100*M+1 :=
      by rw [List.length_finRange];omega
    exact Nat.le_trans (by omega) (frame_margin (code_pos child) (by omega) left right)

end ThinMatmul.RawPort.Repair.Encoder
