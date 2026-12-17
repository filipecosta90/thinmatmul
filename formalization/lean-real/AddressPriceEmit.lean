import AddressPriceEval
import AddressPricePaid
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


/-- Address rows have no general input function or opaque send primitive. -/
inductive Line (p : ℕ) : Type 1
  | copy (k : ℕ)
  | apply {k l : ℕ} {e : Fin k ≃ Fin l} (c : Code e p)

def Line.emit : Line p → List ℕ × ℕ
  | .copy k => (List.ofFn (fun i : Fin k => i.val),k+1)
  | @Line.apply _ k _ _ c =>
    let e := c.run
    (List.ofFn (fun i : Fin k => (e.1 i).val),(1+k)*(e.2+1))

theorem Programmed.line {w : List ℕ} (h : Programmed p w) :
    ∃ a : Line p, a.emit.1 = w := by
  rcases h with ⟨k,rfl⟩ | ⟨k,l,e,⟨c⟩,rfl⟩
  · exact ⟨.copy k,rfl⟩
  · exact ⟨.apply c,by simp only [Line.emit,c.correct.1]⟩

theorem Line.charge (r : Line p) : r.emit.2 ≤ (1+r.emit.1.length)*(p+1) := by
  cases r with
  | copy k =>
    simp only [Line.emit,List.length_ofFn]
    rw [Nat.add_comm 1 k]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | apply c =>
    simp only [Line.emit,List.length_ofFn]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ c.correct.2)

def page : List (Line p) → Page × ℕ
  | [] => ([],0)
  | r::rs =>
    let x := r.emit
    let y := page rs
    (x.1::y.1,x.2+y.2)

def pageFee (p : ℕ) (t : Page) := (t.length + t.flatten.length)*(p+1)

theorem compile_page {ws : Page} (h : ∀ w ∈ ws, Programmed p w) :
    ∃ rs : List (Line p), (page rs).1 = ws := by
  induction ws with
  | nil => exact ⟨[],rfl⟩
  | cons w ws ih =>
    obtain ⟨r,hr⟩ := (h w (by simp)).line
    obtain ⟨rs,hs⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    exact ⟨r::rs,by rw [page]; dsimp only; rw [hr,hs]⟩

theorem page_charge (rs : List (Line p)) :
    (page rs).2 ≤ pageFee p (page rs).1 := by
  induction rs with
  | nil => simp [page,pageFee]
  | cons r rs ih =>
    rw [page]
    simp only [pageFee,List.length_cons,List.flatten_cons,List.length_append] at *
    refine (Nat.add_le_add r.charge ih).trans_eq ?_
    rw [← Nat.add_mul]
    congr 1
    omega

def emit : List (List (Line p)) → File × ℕ
  | [] => ([],0)
  | rs::t =>
    let x := page rs
    let y := emit t
    (x.1::y.1,1+x.2+y.2)

theorem ProgrammedFile.compile {f : File} (h : ProgrammedFile p f) :
    ∃ r : List (List (Line p)), (emit r).1 = f := by
  induction f with
  | nil => exact ⟨[],rfl⟩
  | cons t f ih =>
    obtain ⟨rs,hp⟩ := compile_page (h t (by simp))
    obtain ⟨r,hr⟩ := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    exact ⟨rs::r,by rw [emit];dsimp only;rw [hp,hr]⟩

theorem emit_charge (r : List (List (Line p))) : (emit r).2 ≤ traffic p (emit r).1 := by
  induction r with
  | nil => simp [emit,traffic]
  | cons rs t ih =>
    rw [emit]
    simp only [traffic,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.add_le_add_left (page_charge rs) _) ih

theorem render_book (hm : 0 < m) (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    {x : Pools} (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N) :
    ∃ (f : Flow (K hm) s (returned jobs (n^50) V) q u.kept)
        (rs : List (List (Line (limit N)))),
      Inventory.select hm u.hn z q (Nat.pow_pos (by have := u.hn; omega)) ok =
        some ⟨u.kept,u.fits,f⟩ ∧
      (emit rs).1 = book f ∧ (emit rs).2 ≤ traffic (limit N) (book f) ∧
      traffic (limit N) (book f) ≤ price N ∧
      (Inventory.ticket hm u.hn z q ok).run.1 = (0,[],[],book f) := by
  obtain ⟨f,s,_,h,_,bound,run⟩ := ticket hm u mark ok room
  obtain ⟨rs,eq⟩ := h.compile
  exact ⟨f,rs,s,eq,(emit_charge rs).trans_eq (congrArg _ eq),bound,run⟩

end ThinMatmul.LiveCap.Inventory.Address
