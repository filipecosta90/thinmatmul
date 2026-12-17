import IntegerKernelExact

/-! Reproduce both arrays in their original mixed-radix order by a
signed-integer emitter. Embedding each literal, with its sign, recovers
the entire dense page. The height estimate applies to every occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
namespace ThinMatmul.IntegralAlgebra.Modular
open LiveCap.Inventory (ExactMethod)
open PackedBranch (Job)
open PackedBranch.Parallel (Method)
open Recover (Page Recipe Entry record tables right out before after lenY lenZ)
variable {m n a u v : ℕ} {hm : 0 < m} {j : Job} {X Y : Type}

structure IntegerPage where
  src : ℕ
  rows : List (List ℤ)

namespace IntegerPage
def materialize (m : ℕ) (p : IntegerPage) : Page m :=
  ⟨p.src,p.rows.map (List.map (tower m).D.embed)⟩

def Small (b : ℕ) (p : IntegerPage) := ∀ r ∈ p.rows, ∀ z ∈ r, z.natAbs ≤ b

def write (x : X ≃ Fin u) (y : Y ≃ Fin v) {F : Y → X → K hm}
    (g : ∀ i k, Raw a (F i k)) : IntegerPage :=
  ⟨v,List.ofFn (fun i => List.ofFn fun j => (g (y.symm j) (x.symm i)).val)⟩

theorem write_eq (x : X ≃ Fin u) (y : Y ≃ Fin v) {F : Y → X → K hm}
    (g : ∀ i k, Raw a (F i k)) : materialize m (write x y g) = record x y F := by
  simp only [write,materialize,record,List.map_ofFn,Function.comp_def]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  exact congrArg List.ofFn (funext fun j => (g _ _).integral.symm)

theorem write_small {b : ℕ} (x : X ≃ Fin u) (y : Y ≃ Fin v) {F : Y → X → K hm}
    (g : ∀ i k, Raw a (F i k)) (h : a ≤ b) : (write x y g).Small b := by
  intro r hr z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact (g _ _).height.trans h

abbrev Pair := IntegerPage × IntegerPage
abbrev Group := List Pair

def openPair (m : ℕ) (q : Pair) := (materialize m q.1,materialize m q.2)
def openGroup (m : ℕ) (g : Group) : Entry m := g.map (openPair m)

def writePair (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ) : Pair :=
  let k := make z h w
  (write (before z w (j.b+j.r)) (after z w (lenY j)) k.1,
   write (before z w (j.b+j.r+j.a)) (after z w (lenZ j)) k.2)

theorem pair_eq (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ) :
    openPair m (writePair z h w) = tables z w := by
  simp only [writePair,openPair,write_eq,tables]

theorem pair_small (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (hn : 513 ≤ n) (small : j.p+1 ≤ n^2) :
    (writePair z h w).1.Small (2^(n^29)) ∧ (writePair z h w).2.Small (2^(n^29)) :=
  ⟨write_small _ _ (make z h w).1 (cost_bound z hn small),
    write_small _ _ (make z h w).2 (cost_bound z hn small)⟩

def emit (r : Recipe hm) (h : ExactMethod r.method) : Group :=
  List.ofFn (fun i => writePair r.method h (r.widths i))

theorem emit_eq (r : Recipe hm) (h : ExactMethod r.method) :
    openGroup m (emit r h) = r.emit := by
  simp only [openGroup,emit,List.map_ofFn,Function.comp_def,Recipe.emit]
  exact congrArg List.ofFn (funext fun i => pair_eq r.method h (r.widths i))

def run (rs : List (Recipe hm)) (ok : ∀ r ∈ rs, ExactMethod r.method) : List Group :=
  rs.attach.map (fun r => emit r.val (ok r.val r.property))

theorem run_eq (rs : List (Recipe hm)) (ok : ∀ r ∈ rs, ExactMethod r.method) :
    (run rs ok).map (openGroup m) = rs.map Recipe.emit := by
  simp only [run,List.map_map,Function.comp_def,emit_eq]
  exact List.attach_map_val (l:=rs) (f:=Recipe.emit)

theorem run_height (rs : List (Recipe hm)) (ok : ∀ r ∈ rs, ExactMethod r.method)
    (hn : 513 ≤ n) (small : ∀ r ∈ rs, r.job.p+1 ≤ n^2) :
    ∀ g ∈ run rs ok, ∀ t ∈ g, t.1.Small (2^(n^29)) ∧ t.2.Small (2^(n^29)) := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  intro t ht
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  exact pair_small _ _ _ hn (small i.val i.property)

end IntegerPage
end ThinMatmul.IntegralAlgebra.Modular
