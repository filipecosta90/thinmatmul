import SectionThreeHalfCell

/-! Only cells supporting a potentially successful continuation need
the next grid. All others can emit no paths. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired
open scoped Classical
universe u
variable {K : Type u} [Field K] {ι : Type} {t F H B r J I q : ℕ} {τ ε A α : ℝ} {V : Box}
    {a : Tail.Jobs} {L : Law ι} {o : ι → Fin 3} {prev : List Tail.Move}
    {v v' : Box} {R D : Tensor K} {gs : Chunks}

def chance (gs : Chunks) (f : Tail.Test) (w : List Bool) :=
  Tail.run (1/2) (code gs) (fun y => f (w++y))

theorem chance_cons (f : Tail.Test) (w : List Bool) :
    chance ((a,J)::gs) f w =
    Tail.run (1/2) (Tail.moves a) (fun y => chance gs f (w++y)) := by
  simp only [chance,code,List.flatMap_cons,run_append,List.append_assoc]

structure Frame (F t I : ℕ) (D R : Tensor K) (τ ε A α : ℝ) (V v : Box)
    (L : Law ι) (o : ι → Fin 3) (prev : List Tail.Move) (f : Tail.Test) : Prop where
  ranked : Deg D (L.U.full (component v o R))
  sound : L.Sound F t A I τ (1+ε)
  follows : Tracks F t ε α V L o prev f
  price : ∀ i ∈ L.U.keys, L.p i = Group.unitCost 1 (extent v (o i)) (L.U.dots i)

def Ready (F B r I q : ℕ) (τ ε : ℝ) (V : Box)
    (prev : List Tail.Move) (t : ℕ) (gs : Chunks) (f : Tail.Test) :=
  ∀ p a J rest, gs = p ++ (a,J)::rest → ∃ H : ℕ,
    Cell F H B r I q τ ε a J ∧
    (∀ w, chance rest f w ≤ 1) ∧
    ∀ (w : List Bool), w.length = (prev ++ code p).length →
    ∀ W : Box, Close F (t+p.length) V W (fun k => bits k none (prev ++ code p) w) →
    0 < chance ((a,J)::rest) f w → Space F H B [(a,J)] W

theorem fold (plan : Planned r gs v v')
    (f : Tail.Test) (ready : Ready F B r I q τ ε V prev t gs f)
    (frame : Frame F t I D R τ ε A α V v L o prev (chance gs f))
    (time : t+gs.length ≤ q) :
    ∃ (κ : Type) (Y : Law κ) (y : κ → Fin 3),
      Frame F (t+gs.length) I D R τ ε A α V v' Y y (prev ++ code gs) f := by
  induction plan generalizing ι L o prev t with
  | nil v =>
    simp only [code,List.flatMap_nil,List.append_nil,List.length_nil,Nat.add_zero]
    rw [show chance [] f = f by funext w;simp [chance,code,Tail.run]] at frame
    exact ⟨ι,L,o,frame⟩
  | @cons a J T z z' rest unit last _ ih =>
    obtain ⟨H,s,cap,fund⟩ := ready [] a J rest rfl
    simp only [code,List.flatMap_nil,List.append_nil,List.length_nil,Nat.add_zero] at fund
    let good (i : ι) := Space F H B [(a,J)] (L.U.dots i)
    let w : Wave (Tail.moves a).length ι :=
      ⟨fun i => T.run (o i),fun i => if good i then keep J else fun _ => false,z,fun _ => last⟩
    have eq (i : ι) (h : good i) : w.keep i = keep J := ite_eq_left h
    have fit : w.Fits L F H B 1 := by
      refine ⟨s.fine,s.height,zero_le_one,fun i hi => s.copies (by omega)
        (frame.sound.inventory i hi),fun i _ => unit.valid.prescribed (o i),?_,?_⟩
      · intro i hi
        change L.p i = Group.unitCost 1 (extent (T.v 0) (T.out (o i) [])) (L.U.dots i)
        rw [T.begin,frame.price i hi]
      intro i hi b hb
      by_cases pay : good i
      · rw [eq i pay] at hb
        exact ⟨⟨_,s.guard unit pay (o i) b hb⟩,s.deliver unit pay (o i) b hb⟩
      have : w.keep i = fun _ => false := ite_eq_right pay
      simp [this,Series.selected] at hb
    have mass (i : ι) (h : good i) :
        1-(ε-3*((F:ℝ)*B+1)^3*τ) ≤ totalWeight ((w.S i).selected (w.keep i)) (w.S i).prob := by
      rw [eq i h]
      exact le_trans (by linarith only [s.rate]) (unit.mass (o i))
    let Y := w.next L F H B τ 1
    have step : Frame F (t+1) I D R τ ε A α V z Y Prod.fst
        (prev ++ Tail.moves a) (chance rest f) := by
      refine ⟨frame.ranked.trans ((Stack.post _ _ _ ?_).trans (fit.play R τ)),
        fit.step frame.sound s.tau (by linarith [s.positive]) ?_,?_,fun _ _ => rfl⟩
      · intro i _
        change Deg ((physical K (T.v 0) (o i)).prod R)
          ((physical K (T.v 0) (T.out (o i) [])).prod R)
        rw [T.begin]
        exact Deg.refl _
      · intro i _
        have nn : 0 ≤ totalWeight ((w.S i).selected (w.keep i)) (w.S i).prob :=
          totalWeight.nonnegative _ fun _ _ => (w.S i).positive_probability _
        linarith only [nn,s.rate,show 0 ≤ (2:ℝ)^(-(J:ℝ)) by positivity]
      have follows := frame.follows
      rw [show chance ((a,J)::rest) f = _ from funext (chance_cons f)] at follows
      refine follows.step fit s.divide (fun _ => rfl) unit frame.sound s.positive ?_ cap
      intro i _ b len close pos
      have paid : good i := fund b len _ close (by rw [chance_cons]; exact pos)
      have loss := (w.packet L F H B).charged s.tau i
      rw [Grid.card] at loss
      push_cast at loss
      change totalWeight ((w.S i).selected (w.keep i)) (w.S i).prob ≤
        totalWeight (((w.packet L F H B).threshold τ).paths i) (w.S i).prob + _ at loss
      linarith only [loss,mass i paid]
    have next : Ready F B r I q τ ε V (prev ++ Tail.moves a) (t+1) rest f := by
      intro p b j u e
      have z := ready ((a,J)::p) b j u (by rw [List.cons_append,e])
      rw [List.length_cons,show t+(p.length+1)=t+1+p.length by omega] at z
      simpa only [code,List.flatMap_cons,List.append_assoc] using z
    simp only [List.length_cons] at time
    have paid := ih next step (by omega)
    simpa only [code,List.flatMap_cons,List.append_assoc,List.length_cons,
      show t+(rest.length+1)=t+1+rest.length by omega] using paid

end ThinMatmul.Border.Grow.Half
end
