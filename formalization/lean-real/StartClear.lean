import StartRows

/-! Recover the cleared coefficient in each sparse row. The witness
of integrality enters only the equality proof. No choice of a
preimage is needed to compute the row. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open PackedFourier.X (Clears ClearRow Available)
variable {hm : 0 < m} {h : ℕ} {S : Type}

def recover (x : K hm) (ok : Clears (extension hm).h (m : E m) h x) :
    Coeff (extension hm).h (m : E m) h :=
  ⟨x,Recover.integral hm ((extension hm).h.map (m:E m)^h*x),by
    obtain ⟨y,e⟩ := ok
    rw [← e,Recover.integral_embed]⟩

theorem recover_eq (x : K hm) (ok : Clears (extension hm).h (m : E m) h x) :
    recover x ok = PackedFourier.X.take (extension hm).h (m:E m) h x := by
  rw [PackedFourier.X.take,dite_eq_left ok]
  unfold recover
  have e := (congrArg (Recover.integral hm) ok.choose_spec.symm).trans
    (Recover.integral_embed hm ok.choose)
  congr 1

def atRow (r : Row (K hm) S P) (v : ClearRow (extension hm).h (m:E m) h r) :
    Row (Coeff (extension hm).h (m:E m) h) S P where
  main := (r.main.1,recover _ v.1)
  extra := r.extra.attach.map fun i => (i.val.1,recover _ (v.2 i.val i.property))
  fit := by simp only [List.length_map,List.length_attach];exact r.fit

theorem atRow_eq (r : Row (K hm) S P) (v : ClearRow (extension hm).h (m:E m) h r) :
    atRow r v = coeffs (PackedFourier.X.take (extension hm).h (m:E m) h) r := by
  simp [atRow,coeffs,recover_eq]
  exact List.attach_map_val (l:=r.extra) (f:=fun e => (e.1,PackedFourier.X.take (extension hm).h (m:E m) h e.2))

def integralSteps (l : List (Step (K hm) S P)) (v : Available (extension hm).h (m:E m) h l) :
    StepList hm S P :=
  l.attach.map fun g => ⟨h,fun i => atRow _ (v g.val g.property i)⟩

theorem integralSteps_eq (l : List (Step (K hm) S P)) (v : Available (extension hm).h (m:E m) h l) :
    integralSteps l v = PackedFourier.X.compile (extension hm).h (m:E m) h l := by
  simp [integralSteps,PackedFourier.X.compile,atRow_eq]

end ThinMatmul.IntegralAlgebra.Initial.Replay
