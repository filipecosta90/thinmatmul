import RootProgram

/-! The common root program on arbitrary input superpositions.
The summation list may have repeated terms, and all cells outside the
visible layout are arbitrary before the first step. -/
namespace ThinMatmul.IntegralAlgebra.Initial
open SmoothOrders (needed lengthAt Reserved reservation)
open Population (ell r)
open SingleRun.Spare (reserved)
open IntegralLayers (raw)
open Panel (total total_congr through_total exchange)
noncomputable section

section Linearity
variable {S T L : Type} [Lean.Grind.CommRing L] {P : ℕ}

theorem row_total (r : Layer.Row L S P) (xs : List T) (v : T → S → L) :
    r.eval (fun a => total xs (fun t => v t a)) =
      total xs (fun t => r.eval (v t)) := by
  refine Eq.trans ?_ (exchange (r.main::r.extra) xs (fun e t => e.2 * v t e.1))
  change total (r.main::r.extra) (fun e => e.2 * total xs (fun t => v t e.1)) = _
  apply total_congr
  intro e _
  exact through_total xs (fun t => v t e.1) (e.2 * ·) (Lean.Grind.Semiring.left_distrib _)

theorem run_total (l : List (Layer.Step L S P)) (xs : List T) (v : T → S → L) (s : S) :
    Layer.run l (fun a => total xs (fun t => v t a)) s =
      total xs (fun t => Layer.run l (v t) s) := by
  induction l generalizing v with
  | nil => rfl
  | cons g l ih =>
    have eq : Layer.applyStep g (fun a => total xs (fun t => v t a)) =
        fun a => total xs (fun t => Layer.applyStep g (v t) a) :=
      funext fun a => row_total (g a) xs v
    exact (congrArg (fun z => Layer.run l z s) eq).trans (ih (fun t => Layer.applyStep g (v t)))
end Linearity

variable {m n d p H : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)
  (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
  (G : MultiState.Config (2*d)) (side : ∀ i, (G.factors i).output = .x)

include hd in
theorem initial_ext (v v' : Place n d → K R.1)
    (eq : ∀ a, v ((visible n d).put a) = v' ((visible n d).put a)) :
    Layer.run (raw (initialProgram R hn hu).fs) v ∘ (visible n d).put =
      Layer.run (raw (initialProgram R hn hu).fs) v' ∘ (visible n d).put := by
  have hv : v ∘ (visible n d).put = v' ∘ (visible n d).put := funext eq
  rw [initialProgram,all_parts R hn hd hu _ (fun _ h => h),hv,all_parts R hn hd hu _ (fun _ h => h)]

include hd side in
theorem initial_total {T : Type} (xs : List T) (i : T → Fin (reserved n d))
    (x : T → Fin (2*d) → Fin (reservation n (2^n))) (u : T → K R.1)
    (j : Fin (reserved n d)) (w : Fin (2*d) → Fin (reservation n (2^n)))
    (v : Place n d → K R.1)
    (loaded : ∀ a, v ((visible n d).put a) =
      total xs (fun t => RootSlices.point (i t) (x t) (u t) a)) :
    Layer.run (raw (initialProgram R hn hu).fs) v ((visible n d).put (j,w)) =
      total xs (fun t => u t * (MultiTensor.delta (i t) j *
        PackedFourier.linear G (fun _ => rootTransform R) .x (Fin.val ∘ x t) (Fin.val ∘ w))) := by
  let load (t : T) : Place n d → K R.1 :=
    fun z => ((visible n d).get z).elim 0 (RootSlices.point (i t) (x t) (u t))
  have view (t : T) : load t ∘ (visible n d).put = RootSlices.point (i t) (x t) (u t) := by
    funext a
    simp only [Function.comp_apply,load,Layer.Layout.read,Option.elim_some]
  let all := fun z => total xs (fun t => load t z)
  have he (a) : v ((visible n d).put a) = all ((visible n d).put a) :=
    (loaded a).trans (total_congr _ (fun t _ => (congrFun (view t) a).symm))
  refine (congrFun (initial_ext R hn hd hu v all he) (j,w)).trans ?_
  refine (run_total _ xs load _).trans ?_
  exact total_congr _ (fun t _ => initial_run R hn hd hu G side (i t) j (x t) w (u t)
    (load t) (view t))

end
end ThinMatmul.IntegralAlgebra.Initial
