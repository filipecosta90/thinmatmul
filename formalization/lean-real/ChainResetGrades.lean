import GradedSlots
import ThinMatmul.WindowResetResult

/-! Actual distributions for the inner shear grades. They hold
on each chart of a reset separately, so the chart multiplicities
can change at every step. -/
namespace ThinMatmul.ChainRows.Prefix.Machine
open IntegralAlgebra WindowPower GradedMoments
open BudgetTransfer (GradeLaw)
open WindowShear BlockVariance.Reader
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {S T : Type} {g : T → ℝ}

def Tests (n D C : ℕ) (rows : List S) (τ : ℕ) (f : S → ℝ) : Prop :=
  ∀ b : Band S ℝ, b.τ = τ → b.grade = f → GradeLaw n D C b rows

theorem shear_test (l : List (Root (E m) P)) (bias : Layer.Bias ℝ) (h p : ℕ) (dir : Bool)
    (few : l.length ≤ n^C) (short : l.length ≤ 4*D) :
    Tests n D C (slots (h+1) l).entries 2 (shear bias h p 1 dir l).grade := by
  intro b hb he
  refine .array _ (shear bias h p 1 dir l).digits ?_ ?_ ?_
  · rwa [shear_bits]
  · apply (variance_range _).2.trans
    rw [List.length_map,shear_bits,hb]
    exact_mod_cast (show l.length ≤ D*2^2 by omega)
  · rw [he,← shear_rows h l bias p 1 dir,(shear bias h p 1 dir l).law]

theorem block_test (l : List (Root (E m) P)) (bias : Layer.Bias ℝ) (h : ℕ)
    (few : l.length ≤ n^C) (short : l.length ≤ 4*D) (A : Labels l → Matrices l)
    (bound : P ≤ Q) (b : Layer.Block (E m) (WindowShear.Cells (h+1) l) ℝ Q)
    (hb : b ∈ widenProgram bound (varyBlocks bias h l A)) :
    Tests n D C (slots (h+1) l).entries 2 b.grade := by
  obtain ⟨a,ha,rfl⟩ := widenProgram_mem bound hb
  have e := List.mem_map_of_mem (f:=layout) ha
  rw [vary_layout] at e
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp e
  have cg : c.grade = a.grade := congrArg (fun i => i.2.2.1) eq
  change Tests _ _ _ _ _ a.grade
  rw [← cg]
  have each (p : ℕ) (hm : c ∈ matchingBlocks bias h l p) :
      Tests n D C (slots (h+1) l).entries 2 c.grade := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · intro b _ he
      exact .zero _ (fun i _ => by rw [he]; rfl)
    · exact shear_test l bias h p true few short
    · exact shear_test l bias h p false few short
    · exact shear_test l bias h p true few short
  exact (List.mem_append.mp hc).elim (each 0) (each 1)

theorem stage {l : List (BlockVariance.Reader (E m) n)} (w : Stage l)
    (hn : 2 ≤ n) (bias : Layer.Bias ℝ) (h : ℕ)
    (few : l.length ≤ n^C) (short : l.length ≤ 4*D) :
    ∀ b ∈ (Tape.ofChunk (w.compile bias h hn)).inner,
      GradeLaw n D C b (slots (h+1) (roots l)).entries := by
  suffices e : (Tape.ofChunk (w.compile bias h hn)).Scores
      (Tests n D C (slots (h+1) (roots l)).entries) from fun b hb => e b hb b rfl rfl
  apply Tape.join_scores
  · apply Tape.shears_scores
    exact block_test (roots l) bias h (by simpa [roots] using few)
      (by simpa [roots] using short) w.choice (Window.Split.fit hn)
  · exact fun _ e => False.elim (List.not_mem_nil e)

theorem bundle {X : Type} {I : X → Type} {p : Partition T I}
    (b : Bundle (E m) P g p) (s : Schedule T) (sx : ∀ x, Schedule (I x)) (xs : List X)
    (perm : s.entries.Perm (xs.flatMap fun x => (sx x).entries.map (p.put x)))
    (ok : ∀ x, ∀ q ∈ (b.localRun x).inner, GradeLaw n D C q (sx x).entries) :
    ∀ q ∈ b.tape.inner, GradeLaw n D C q s.entries := by
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  refine .perm ?_ perm.symm
  clear perm
  induction xs with
  | nil => exact .zero _ (by simp)
  | cons x xs ih =>
    exact .append (Graded.transfer (p.put x) (b.heights i x)
      (congrArg Tick.τ (b.tick i x)).symm (ok x _ (b.listed i x))) ih

theorem reset (z : Reset (E m) n r g) (hn : 2 ≤ n) (bias : Layer.Bias ℝ) (h : ℕ)
    (few : r ≤ n^C) (short : r ≤ 4*D)
    (s : Schedule (Carrier (h+1) r T)) (nd : s.entries.Nodup) :
    ∀ q ∈ (z.tape bias h hn).inner, GradeLaw n D C q s.entries := by
  let sx := fun x => slots (h+1) (roots (z.readers x))
  have perm := (z.layout (h+1)).rows_perm sx z.classes s nd
    (fun x => slots_distinct _ (z.readers x)) z.distinct
  exact bundle (z.bundle bias h hn) s sx _ perm (fun x =>
    stage (z.stage x) hn bias h (by rw [z.count]; exact few) (by rw [z.count]; exact short))

theorem inner (ws : List (Reset (E m) n r g)) (hn : 2 ≤ n) (bias : Layer.Bias ℝ) (h : ℕ)
    (few : r ≤ n^C) (short : r ≤ 4*D)
    (s : Schedule (Carrier (h+1) r T)) (nd : s.entries.Nodup) :
    ∀ q ∈ (Reset.sequence bias h hn ws).inner, GradeLaw n D C q s.entries := by
  induction ws with
  | nil => intro _ hq; contradiction
  | cons z ws ih =>
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact reset z hn bias h few short s nd q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    simpa only [List.map_id] using
      (Graded.transfer (a:=a) (b:=shift (z.tape bias h hn).steps.length a) id (fun _ => rfl) rfl (ih a ha))


theorem grades (ws : ReaderPolicy.WindowData.Windows (E m) n r g) (hn : 2 ≤ n)
    (h : ℕ) (few : r ≤ n^C) (short : r ≤ 4*D) (s : Schedule (Carrier (h+1) r T))
    (nd : s.entries.Nodup) (pos : 0 < τ) (outer : Tests n D C s.entries τ (g ∘ Prod.snd)) :
    ∀ b ∈ (Reset.sequence Layer.fieldBias h hn (ws.map ReaderPolicy.WindowData.reset)).bands τ pos,
      GradeLaw n D C b s.entries := by
  intro b hb
  rcases List.mem_cons.mp hb with hq | hq
  · subst b; exact outer _ rfl rfl
  · exact inner _ hn Layer.fieldBias h few short s nd b hq

open BlockVariance (digits labels_law neutral unchanged blockMoves)

theorem outer_test (l : List (BlockVariance.Reader (E m) n)) (h : ℕ)
    (few : (BlockVariance.Reader.moves l).length+1 ≤ n^C)
    (flat : ∀ x, multiplicity (roots l) x = B)
    (small : variance (BlockVariance.bits ℝ (BlockVariance.Reader.moves l)) ≤ (D:ℝ)*(τ:ℝ)^2) :
    Tests n D C (carrier h l).entries τ (globalGrade ℝ l ∘ Prod.snd) := by
  intro b hb hg
  refine .array _ (digits ℝ (BlockVariance.Reader.moves l) ++
    [neutral ℝ (h^(roots l).length*B)]) ?_ ?_ ?_
  · simpa [BlockVariance.digits] using few
  · rwa [unchanged,hb]
  · have eq := labels_law ℝ h _ flat (decode l) (List.Perm.of_eq (order l))
    rw [hg]
    simpa only [carrier,List.map_map,Function.comp_def,globalGrade,Carrier.collect,
      Partition.along,id_eq,labels_unpack,centered_eq] using eq

theorem block_test_outer {k d b : ℕ} (l : List (BlockVariance.Reader (E m) n)) (h : ℕ)
    (few : (BlockVariance.Reader.moves l).length+1 ≤ n^C)
    (flat : ∀ x, multiplicity (roots l) x = B) (bands : List ℕ)
    (short : bands.length ≤ k^2)
    (same : (BlockVariance.Reader.moves l).Perm (blockMoves d b bands)) (small : d ≤ 4*D) :
    Tests n D C (carrier h l).entries (4*k) (globalGrade ℝ l ∘ Prod.snd) := by
  apply outer_test l h few flat
  apply (block_variance l bands short same).trans
  exact_mod_cast (show d*(2*k)^2 ≤ D*(4*k)^2 from
    (Nat.mul_le_mul_right _ small).trans (by exact le_of_eq (by ring)))

theorem partition {X : Type} {I : X → Type} (p : Partition T I)
    (s : Schedule T) (sx : ∀ x, Schedule (I x)) (xs : Schedule X)
    (nd : s.entries.Nodup) (nx : xs.entries.Nodup) (ni : ∀ x, (sx x).entries.Nodup)
    (law : ∀ x, Tests n D C (sx x).entries τ (g ∘ p.put x)) :
    Tests n D C s.entries τ g := by
  intro b hb hg
  refine .perm ?_ (p.rows_perm sx xs s nd ni nx).symm
  induction xs.entries with
  | nil => exact .zero _ (by simp)
  | cons x xs ih =>
    let a : Band (I x) ℝ := ⟨b.lo,b.hi,τ,hb ▸ b.positive,g ∘ p.put x,b.charge⟩
    exact .append (Graded.transfer (a:=a) (b:=b) (p.put x)
      (fun i => congrFun hg _) hb (law x a rfl rfl)) ih

end
end ThinMatmul.ChainRows.Prefix.Machine
