import WindowRecordFinal

/-! Binary emission without re-embedding the signed coordinates.
An empty page must have no input columns, since a split never
increases its reader cardinality. Thus even the source count is
recovered from the emitted rows. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 16000
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch (Job Shapes Dots Plan Pooled Pools)
open LiveCap LiveCap.Inventory
open Cascade.Compile (Poly)
open Bits
attribute [local instance high] wired
variable {m n d s N P B H : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V : Dots} {q : Plan s jobs F G} {z : Adaptive}

def stitch {X : Type} (f : X → Word) (xs : List X) : Word :=
  xs.flatMap (fun x => true::f x) ++ [false]

theorem stitch_eq {X Y : Type} (f : Y → Word) (g : X → Y) (c : Codec X)
    (xs : List X) (eq : ∀ x ∈ xs, f (g x) = c.send x) :
    stitch f (xs.map g) = c.many.send xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    have t := ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))
    simp only [stitch,Codec.many] at t
    simp only [stitch,Codec.many,List.map_cons,List.flatMap_cons,List.append_assoc,
      eq a List.mem_cons_self,t]

def pageWord (B : ℕ) (p : Numbers m) : Word :=
  unary.send (p.head?.getD []).length ++
    stitch (stitch fun v => (signed B).many.send (List.ofFn v)) p

theorem page_eq {p : Page m} (h : Page.Bounds P B p) :
    pageWord B p.coordinates = (page m B).send p := by
  have l : (p.coordinates.head?.getD []).length = p.src := by
    rcases p with ⟨v,_|⟨r,rs⟩⟩
    · have hv : v ≤ ([] : List (List (E m))).length := h.1
      exact Nat.le_zero.mp hv |>.symm
    · exact (List.length_map _).trans (h.2.2 r List.mem_cons_self).1
  rw [pageWord,l]
  exact congrArg (unary.send p.src ++ ·)
    (stitch_eq _ _ (coeff m B).many p.rows fun a _ =>
      stitch_eq _ _ (coeff m B) a fun _ _ => rfl)

def entryWord (B : ℕ) (e : List (Numbers m × Numbers m)) : Word :=
  stitch (fun z => pageWord B z.1 ++ pageWord B z.2) e

theorem entry_eq (r : Recipe hm) (h : r.Fits s n P) :
    entryWord (n^29) (r.emit.map rowNumbers) = (entry m (n^29)).send r.emit := by
  apply stitch_eq _ _ ((page m (n^29)).pair (page m (n^29)))
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  have t := tables_ok r.method _ (h.2 i)
  exact congrArg₂ (· ++ ·) (page_eq t.1) (page_eq t.2.1)

theorem file_eq (rs : List (Recipe hm)) (h : ∀ r ∈ rs, r.Fits s n P) :
    stitch (entryWord (n^29)) (rowsOf (rs.map Recipe.emit)) =
      (file m (n^29)).send (rs.map Recipe.emit) := by
  apply stitch_eq _ _ (entry m (n^29))
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact entry_eq _ (h _ hr)

def write (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) (N : ℕ) :
    Option (Word × ℕ) :=
  (issue hm hn z q pos ok N (unitFee N)).map fun a =>
    let w := stitch (entryWord (n^29)) a.1
    (w,a.2+w.length)

def fileLimit (N : ℕ) := limit N + budget N

theorem fileLimit_poly : Poly fileLimit := by
  have p := Poly.linear
  have c := Poly.constant
  have join {a b : ℕ → ℕ} (ha : Poly a) (hb : Poly b) :
      Poly (fun i => Bits.cost (a i) (b i)) := (ha.mul (hb.add (c 1))).add (c 1)
  have u := p.power 1001
  have v := join (p.power 2456) ((p.power 29).add (c 2))
  have w := (u.add (c 1)).add (join u (join u v))
  exact limit_poly.add (join (p.power 2068) (join ((c 2).mul p) (w.add w)))

theorem write_exact (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j) :
    ∃ w fee, write hm u.hn z q pos ok N = some (w,fee) ∧
      fee ≤ fileLimit N ∧ exportBits hm u.hn z q pos ok = some w ∧
      ∀ tail, generate hm u.hn z q pos ok =
        some ((file m (n^29)).get (w++tail)).1 ∧ ((file m (n^29)).get (w++tail)).2 = tail := by
  obtain ⟨f,hf,h,fit,w,emit,le,tail⟩ :=
    export_ok LiveChart.Front.crossing hm u mark pos ok room hd sm size
  obtain ⟨fee,e,b,_⟩ := issue_billed hm u mark pos ok room hd sm size f h.1 hf (unitFee N)
  have a : (file m (n^29)).send ((sequences hm f).map Recipe.emit) = w := by
    rw [exportBits,generate_eq,hf] at emit
    exact Option.some.inj emit
  refine ⟨w,fee+w.length,?_,Nat.add_le_add b le,emit,?_⟩
  · rw [write,e,Option.map_some,file_eq _ fit,a]
  · intro t
    rw [tail t,generate_eq,hf]
    exact ⟨rfl,rfl⟩

end ThinMatmul.IntegralAlgebra.Recover.Radix
