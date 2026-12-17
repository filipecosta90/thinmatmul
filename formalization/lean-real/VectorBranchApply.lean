import VectorBranchBanks

/-!
# Graded staging on the original register array

The program first copies the live coordinates, using the same
loading map as the ungraded reader. All further layers time-share
one spare bank. Only the live part of the array needs space in it.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Buffer
open IntegralLayers (raw cleared exponent)
open ChainRows (Stages BlockAddr Ports atPort Limit locate locate_at)
open PackedRestriction (Dimensions Wire Slot wires wires_nd)
open PackedReserve (Within wires_all)
open BodyColumns (Grid)
open WindowPower (budget)
noncomputable section
open Classical
variable {n D C P B m h d k c t u H : ℕ} {hm : 0 < m} {X S I Z J : Type}
    {xs : List X} {zs : List Z} {js : List J} {s : Schedule S} {w : Limit}

def sub (xs : List X) : Schedule (On xs) := ⟨xs.attach,List.mem_attach _⟩

def registers (v : Schedule I) (xs : List X) : Schedule (Σ _ : I, On xs) where
  entries := (v.pair (sub xs)).entries.map (fun t => ⟨t.1,t.2⟩)
  covers y := List.mem_map.mpr ⟨(y.1,y.2),(v.pair (sub xs)).covers _,rfl⟩

theorem size (v : Schedule I) :
    (registers v xs).size = v.size * xs.length := by
  change (List.map _ _).length = _
  rw [List.length_map]
  exact (Schedule.size_pair ..).trans (by simp [sub,Schedule.size])

theorem unique (v : Schedule I) (nd : v.entries.Nodup) (nx : xs.Nodup) :
    (registers v xs).entries.Nodup :=
  List.Nodup.map (by
    intro x y e
    exact Prod.ext (congrArg Sigma.fst e) (congrArg Sigma.snd e))
    (Dense.distinct_pair v (sub xs) nd nx.attach)

theorem active {act : I → X → (Z → K hm) → K hm} (hn : 0 < n) (hd : 0 < D)
    (sd : s.entries.Nodup) (v : Schedule I) (nd : v.entries.Nodup) (nx : xs.Nodup)
    (dst : Fin h × (Σ _ : I, On xs) ↪ S) (q : Fin h → I → On zs → S)
    (g : ∀ i, Loader hm P B d xs zs (act i)) (room : (h+1)*(v.size * xs.length) ≤ s.size)
    (steps : 1+d*(h*2) ≤ w.steps) (grade : 1+d*(h*2) ≤ w.grade) :
    ∃ code : ChainRows.Program hm n D C (P+1) B s true w,
      ∀ (v : S → K hm) (data : Fin h → I → Z → K hm),
        (∀ b i z, v (q b i z) = data b i z.val) →
        ∀ b i x, Layer.run (raw code.fs) v (dst (b,⟨i,x⟩)) = act i x.val (data b i) := by
  obtain ⟨gs,len,scale,bits,run⟩ := Stack.parallel (I:=I) (X:=fun _ => On xs)
    (fun i => (g i).fs) (fun i => (g i).len) (fun i => (g i).bits) (fun i => (g i).scale)
  obtain ⟨f,eff,e⟩ := program (C:=C) hn hd (unique v nd nx) sd dst (by rw [size]; exact room) gs scale bits
  let line := fun y => (locate dst y).bind fun r => ((g r.2.1).line r.2.2).map (q r.1 r.2.1)
  let W := Graded.wire hm n D C (P+1) s line
  have ew : Eff B 1 W := ⟨rfl,rfl,rfl,Graded.wire_small _⟩
  have ea := ew.append eff
  rw [len] at ea
  refine ⟨⟨(W.append f).fs,ea.1.trans_le steps,ea.2.2.1.trans_le (Nat.zero_le _),
    ea.2.2.2,fun _ => ⟨_,rfl,ea.2.1.trans_le grade⟩⟩,?_⟩
  intro y data hy b i x
  change Layer.run (raw (W.append f).fs) y (dst (b,⟨i,x⟩)) = _
  rw [run_append,e,run]
  refine Eq.trans ?_ ((g i).load (data b i) x)
  apply congrArg (fun z => Layer.run (raw (g i).fs) z x)
  funext z
  unfold W
  rw [Graded.wire_eval]
  simp only [line,locate_at,Option.bind_some]
  cases he : (g i).line z with
  | none => rfl
  | some a => exact hy _ _ _

variable {A L M R : Dimensions} {cap : Within t M R} {a : Fin 3}
    {f : Slot → Wire M t → K hm}

theorem on_grid (hn : 0 < n) (hd : 0 < D) (sd : s.entries.Nodup)
    (nx : xs.Nodup) (nj : js.Nodup) (split : Fin h × Fin u ≃ Fin H)
    (dst : BlockAddr H xs js R t ↪ S) (q : Ports H zs S)
    (grid : Grid hm c k t A L M R cap a f)
    (stage : X → J → (Z → K hm) → Slot → K hm)
    (g : ∀ j ∈ js, ∀ z, Nonempty (Loader hm P B d xs zs
      (fun x data => grid.load (stage x j data) z)))
    (room : (h+1)*(u*(xs.length*(js.length*(wires R t).length))) ≤ s.size)
    (steps : 1+d*(h*2) ≤ w.steps) (grade : 1+d*(h*2) ≤ w.grade) :
    Stages n D C (P+1) B s true w dst q grid stage := by
  let U := Fin u × On js × Wire R t
  let ws : Schedule (Wire R t) := ⟨wires R t,wires_all _ _⟩
  let v : Schedule U := (Schedule.fin u).pair ((sub js).pair ws)
  have nd : v.entries.Nodup := Dense.distinct_pair _ _ (List.nodup_finRange _)
    (Dense.distinct_pair _ _ nj.attach (wires_nd ..))
  have le : (h+1)*(v.size * xs.length) ≤ s.size := by
    have e : v.size = u*(js.length*(wires R t).length) := by
      unfold v U
      rw [Schedule.size_pair,Schedule.size_pair,Schedule.size_fin]
      simp [sub,ws,Schedule.size]
    rw [e]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using room
  let put : Fin h × (Σ _ : U, On xs) ↪ S :=
    ⟨fun r => dst (split (r.1,r.2.1.1),r.2.2,r.2.1.2),by
      rintro ⟨b,⟨i,j⟩,x⟩ ⟨b',⟨i',j'⟩,x'⟩ e
      obtain ⟨a,h⟩ := Prod.mk.inj (dst.injective e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (split.injective a)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl⟩
  let act := fun (i : U) (x : X) (data : Z → K hm) => grid.load (stage x i.2.1.val data) i.2.2
  have c := active (C:=C) (act:=act) hn hd sd v nd nx put (fun b i z => q (split (b,i.1),z))
    (fun i => Classical.choice (g i.2.1.val i.2.1.property i.2.2)) le steps grade
  obtain ⟨code,run⟩ := c
  refine ⟨code,?_⟩
  intro y data hy i x j z
  obtain ⟨⟨b,i⟩,rfl⟩ := split.surjective i
  exact run y (fun b r => data (split (b,r.1))) (fun b r t => hy _ t.val t.property) b (i,j,z) x

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Buffer
