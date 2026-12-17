import WindowSearch

set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 680000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (delta)
open BodyColumns.Action (extend)
open IntegralLayers (raw cleared exponent)
open Panel (total)
attribute [local instance high] wired
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m P B d : ℕ} {hm : 0 < m} {X Y Z U : Type} {xs : List X} {ys : List Y}

abbrev Wire (xs : List X) (ys : List Y) (F : Y → X → K hm) :=
  {entry : On ys → On xs // Function.Injective entry ∧ ∀ y x, F y.val x = @delta _ (K hm) _ (fun i j => Classical.propDecidable (i=j)) (entry y).val x}

@[macro_inline] def Wire.make {F : Y → X → K hm} (j : Y → X)
    (ok : ∀ y ∈ ys, j y ∈ xs) (inj : ∀ u ∈ ys, ∀ v ∈ ys, j u = j v → u = v)
    (h : ∀ y x, F y x = @delta _ (K hm) _ (fun a b => Classical.propDecidable (a=b)) (j y) x) :
    Wire xs ys F :=
  ⟨fun y => ⟨j y.1,ok _ y.2⟩,fun a b e => Subtype.ext (inj _ a.2 _ b.2 (congrArg Subtype.val e)),
    fun y => h y.val⟩

@[macro_inline] def Wire.map [DecidableEq X] (hm : 0 < m) (j : Y → X)
    (ok : ∀ y ∈ ys, j y ∈ xs) (inj : Function.Injective j) :
    Wire xs ys (fun y => delta (K:=K hm) (j y)) :=
  Wire.make j ok (fun _ _ _ _ e => inj e) (fun _ _ => same_delta _ _)

structure TapeData (hm : 0 < m) (P B : ℕ) (X Y : Type) where
  entry : Y → X
  inj : Function.Injective entry
  fs : StepList hm X P
  bits : ∀ g ∈ cleared fs, EdgeBits m B g
  scale : exponent fs = 0

abbrev SeqCode (P B d : ℕ) {X Y : Type} (F : Y → X → K hm) :=
  {r : TapeData hm P B X Y // (∀ y x, Layer.run (raw r.fs)
    (@delta X (K hm) _ (fun a b => Classical.propDecidable (a=b)) (r.entry y)) x = F y x) ∧
    r.fs.length ≤ d}

namespace SeqCode
variable {F : Y → X → K hm}

def cert (c : SeqCode P B d F) : VectorBranch.Circuit hm P B X Y F :=
  ⟨c.val.entry,c.val.inj,c.val.fs,c.val.bits,c.val.scale,c.property.1⟩

@[macro_inline] def ofRun (c : Run P B d F) : SeqCode P B d F :=
  ⟨⟨c.data.entry,c.data.inj,c.data.fs,c.data.bits,c.data.scale⟩,c.data.correct,c.length⟩

@[macro_inline] def routed {F : Y → X → K hm} (j : Y → X) (inj : Function.Injective j)
    (eq : ∀ y x, @delta _ (K hm) _ (fun a b => Classical.propDecidable (a=b)) (j y) x = F y x) :
    SeqCode P B d F :=
  ⟨⟨j,inj,[],by simp [cleared],rfl⟩,eq,Nat.zero_le _⟩

@[macro_inline] def input (c : SeqCode P B d F) {G : Z → X → K hm}
    (j : Z → Y) (inj : Function.Injective j) (h : ∀ z x, F (j z) x = G z x) : SeqCode P B d G :=
  ⟨⟨c.val.entry ∘ j,c.val.inj.comp inj,c.val.fs,c.val.bits,c.val.scale⟩,
    fun z x => (c.2.1 _ _).trans (h z x),c.2.2⟩

@[macro_inline] def output (c : SeqCode P B d F) {G : Y → Z → K hm}
    (e : X ≃ Z) (h : ∀ y x, F y x = G y (e x)) : SeqCode P B d G := by
  refine ⟨⟨e ∘ c.val.entry,e.injective.comp c.val.inj,
    c.val.fs.map (enlarge e (fun z => some (e.symm z))),?_,?_⟩,?_,?_⟩
  · rw [enlarge_equiv]
    exact (c.cert.output e h).bits
  · rw [enlarge_equiv]
    exact (c.cert.output e h).scale
  · dsimp only;rw [enlarge_equiv]
    exact (c.cert.output e h).correct
  · exact List.length_map _ |>.le.trans c.2.2

@[macro_inline] def keep (c : SeqCode P B d F) :
    SeqCode P B d (fun (y : Y × U) (x : X × U) =>
      F y.1 x.1 * @delta U (K hm) _ (fun i j => Classical.propDecidable (i=j)) y.2 x.2) := by
  refine ⟨⟨fun y => (c.val.entry y.1,y.2),
    (fun _ _ h => Prod.ext (c.val.inj (congrArg Prod.fst h)) (congrArg (@Prod.snd X U) h)),
    c.val.fs.map (BodyColumns.along Prod.fst (fun t i => (i,t.2))),?_,?_⟩,?_,?_⟩
  · simpa only [cert,VectorBranch.Circuit.pair,VectorBranch.Circuit.route,List.map_nil,List.append_nil]
      using (c.cert.pair (VectorBranch.Circuit.route hm P B (id : U → U) Function.injective_id)).bits
  · simpa only [cert,VectorBranch.Circuit.pair,VectorBranch.Circuit.route,List.map_nil,List.append_nil]
      using (c.cert.pair (VectorBranch.Circuit.route hm P B (id : U → U) Function.injective_id)).scale
  · intro y x
    have h := (c.cert.pair (VectorBranch.Circuit.route hm P B (id : U → U) Function.injective_id)).correct y x
    simp only [VectorBranch.Circuit.pair,VectorBranch.Circuit.route,List.map_nil,List.append_nil,id_eq] at h
    exact h
  · exact List.length_map _ |>.le.trans c.2.2

@[macro_inline] def prepend [DecidableEq U] {us : List U} {F : Y → X → K hm}
    (c : SeqCode P B d (fun y (x : On xs) => F y x.val)) {G : X → U → K hm}
    (r : Wire us xs G) (nd : xs.Nodup) :
    SeqCode P B d (fun y (u : On us) => total xs (fun x => F y x * G x u.val)) := by
  have eq : enlarge (P:=P) (hm:=hm) r.1 (probe xs.attach r.1) = extend r.1 :=
    enlarge_eq ⟨r.1,r.2.1⟩ _ (probe_locate xs.attach (List.mem_attach xs) (⟨r.1,r.2.1⟩ : On xs ↪ On us))
  refine ⟨⟨r.1 ∘ c.val.entry,r.2.1.comp c.val.inj,
    c.val.fs.map (enlarge r.1 (probe xs.attach r.1)),?_,?_⟩,?_,?_⟩
  · rw [eq]; exact BodyColumns.Action.extend_bits _ _ c.val.bits
  · simp only [eq]
    simpa only [exponent,List.map_map,Function.comp_def,extend] using c.val.scale
  · simp only [eq]
    let t : VectorBranch.Circuit hm P B (On us) (On xs) (fun y x => G y.val x.val) :=
      ⟨r.1,r.2.1,[],by simp [cleared],rfl,by
        intro u v
        rw [r.2.2]
        simp only [raw,List.map_nil,Layer.run,List.foldl_nil,delta,Subtype.ext_iff]
        split <;> rfl⟩
    have h := ((t.after c.cert xs.attach nd.attach (List.mem_attach _)).eq
      (F':=fun y (u : On us) => total xs (fun x => F y x * G x u.val))
      (fun y u => attached xs (fun x => F y x * G x u.val))).correct
    simp only [cert,VectorBranch.Circuit.eq,VectorBranch.Circuit.after,t,List.append_nil] at h
    exact h
  · exact List.length_map _ |>.le.trans c.2.2

end SeqCode
end ThinMatmul.IntegralAlgebra.Recover

