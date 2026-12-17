import AddressPriceChosen

/-! Scripts are generated as data. The site hypothesis is used only in proofs of
bounds and is erased, so the compiler does not require a numerical certificate
or any precomputed addresses as input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveCap.Inventory.Address
open PackedBranch (Job Layout Dots Shapes Plan Pooled Pools returned)
open PackedBranch.Parallel (Method Flow Relabel Frame)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank)
open BlockVariance (Move)
open ReaderSwap (Digit)
open Cascade.Compile (Poly)
variable {m s n k d N p b c : ℕ} {hm : 0 < m} {j : Job} {a : RunClock.Config}
  {u : Method (K hm) j} {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


namespace Build
attribute [local csimp] Computed.Storage.returned_compiled

theorem pages (rs : List (List (Line p))) :
    (emit rs).1 = rs.map (fun v => (page v).1) := by
  induction rs with
  | nil => rfl
  | cons l rs ih => rw [emit,List.map_cons];dsimp only;rw [ih]

def expand {f : Flow (K hm) s W q V} (h : Scripts p f) :=
  List.ofFn (fun i => (h i).val)

theorem expansion {f : Flow (K hm) s W q V} (h : Scripts p f) :
    (emit (expand h)).1 = book f ∧
    (emit (expand h)).2 ≤ traffic p (book f) := by
  have eq : (emit (expand h)).1 = book f := by
    rw [pages,expand,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (h i).property)
  exact ⟨eq,(emit_charge (expand h)).trans_eq (congrArg _ eq)⟩

variable {x : Pools}

/-- The two levels of outside arguments are the actual inputs to
'Inventory.select'. No relabelling functions are provided by the caller. -/
def compile (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (ok : Pooled jobs (n^50) V x)
    (N : ℕ) (verified : Actual z q n N V) : Option (List (List (Line (limit N)))) :=
  match hit : Inventory.select hm hn z q (Nat.pow_pos (by omega)) ok with
  | none => none
  | some c => some (expand (selected hn verified _ ok c hit))

def execute (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (ok : Pooled jobs (n^50) V x)
    (N : ℕ) (verified : Actual z q n N V) : Option (File × ℕ) :=
  (compile hm hn z q ok N verified).map emit

theorem compile_hit (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (ok : Pooled jobs (n^50) V x)
    (N : ℕ) (verified : Actual z q n N V)
    (c : Flow.Crop (K hm) s (returned jobs (n^50) V) q V)
    (hit : Inventory.select hm hn z q (Nat.pow_pos (by omega)) ok = some c) :
    ∃ fee, execute hm hn z q ok N verified = some (book c.f,fee) ∧
      fee ≤ traffic (limit N) (book c.f) := by
  unfold execute compile
  split
  · rename_i miss
    exact False.elim (by rw [hit] at miss; contradiction)
  · rename_i y h
    obtain rfl := Option.some.inj (h.symm.trans hit)
    let r := selected hn verified _ ok y h
    have proof := expansion r
    exact ⟨(emit (expand r)).2, congrArg some (Prod.ext proof.1 rfl),proof.2⟩

theorem execute_exact (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) (ok : Pooled jobs (n^50) V x)
    (room : 2^(n*d) ≤ N) :
    ∃ f fee,
      execute hm u.hn z q ok N ⟨d,u,mark,room⟩ = some (f,fee) ∧
      Inventory.generate hm u.hn z q (Nat.pow_pos (by have := u.hn;omega)) ok = some f ∧
      fee ≤ traffic (limit N) f ∧ traffic (limit N) f ≤ price N ∧
      (Inventory.ticket hm u.hn z q ok).run.1 = (0,[],[],f) := by
  obtain ⟨f,hf,_,_,_,total,eq⟩ := ticket hm u mark ok room
  obtain ⟨fee,hit,cap⟩ := compile_hit hm u.hn z q ok N ⟨d,u,mark,room⟩ _ hf
  exact ⟨book f,fee,hit,by rw [generate_eq,hf];rfl,cap,total,eq⟩

end Build

end ThinMatmul.LiveCap.Inventory.Address
