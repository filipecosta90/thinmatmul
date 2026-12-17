import AddressPriceStep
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


def Tree (b : ℕ) :
    {jobs : List Job} → {F G : Shapes s} → {q : Plan s jobs F G} → {V : Dots} →
    Flow (K hm) s W q V → Prop
  | _,_,_,_,_,.done r => Tagged r b
  | _,_,_,_,_,.fork f g => Tagged f.openAt b ∧ ∀ i, Tree b (g i)
  | _,_,_,_,_,.sort _ _ => False

variable {rs : List Stamp} {ws : List (List Stamp)}

theorem compiled_attempt (hn : 513 ≤ n) (a : RunClock.Config)
    (fuel : ℕ) (q : Plan s jobs F G)
    (x : Board s n ws.length (rs++ws.flatten) V)
    (v : Checked hm a W rs ws q x)
    (hit : attempt hm hn a W fuel rs ws q x = some v)
    (nn : n ≤ N) (hs : s ≤ 2*N) (hk : ws.length ≤ 2*N)
    (deck : DeckOK N (rs++ws.flatten)) (hx : Supported p x)
    (budget : 2*(p+fuel*quantum N)+quantum N ≤ b) :
    Tree b v.val := by
  induction fuel generalizing jobs F G V rs ws p with
  | zero => simp [attempt] at hit
  | succ fuel ih =>
    rw [Nat.succ_mul fuel] at budget
    cases rs with
    | nil =>
      cases ws with
      | nil =>
        cases q with
        | done =>
          rw [attempt] at hit
          split at hit
          · obtain rfl := Option.some.inj hit
            rw [Tree]
            exact fun _ => .inl fun _ => rfl
          · contradiction
        | fork | sort => simp [attempt] at hit
      | cons rs ws =>
        rw [attempt] at hit
        obtain ⟨q',eq,rfl⟩ := Option.map_eq_some_iff.mp hit
        rw [List.length_cons] at hk
        exact ih _ _ q' eq (by omega) deck (renewed x hx hs) (by omega)
    | cons e rs =>
      cases q with
      | done | sort => simp [attempt] at hit
      | fork l tail =>
        rw [attempt] at hit
        split at hit <;> [rename_i stamp; contradiction]
        split at hit <;> [rename_i small; contradiction]
        split at hit <;> [rename_i wide; contradiction]
        dsimp only at hit
        split at hit <;> [rename_i ok; contradiction]
        obtain rfl := Option.some.inj hit
        rw [Tree]
        have sm := small.trans (Nat.pow_le_pow_left nn _)
        have hi := fun i => (wide i).trans (Nat.pow_le_pow_left nn _)
        constructor
        · intro i
          rcases play_ok x l (methodFor hm stamp).property.1 hx hs hk deck sm hi i with a|⟨f,h,g⟩
          · exact .inl a
          · exact .inr ⟨f,h.up (by omega),g⟩
        · intro r
          exact ih _ _ _ (Option.some_get (ok r)).symm hk
            (DeckOK.rest (e:=e) deck)
            (advance_ok x l r (methodFor hm stamp).property.1 hx hs hk deck sm hi) (by omega)

theorem stamps_fit (h : List.Forall₂ (Fits a) es jobs)
    (small : ∀ j ∈ jobs, j.p+1 ≤ N^2) : ∀ e ∈ es, Single N e := by
  induction h with
  | nil => simp
  | @cons e j es jobs stamp tail ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · have eq : (glyph v).n = v.1.u-1 := by
        have := stamp.valid.1
        unfold glyph Move.n
        dsimp; omega
      unfold Single
      rw [eq]
      exact stamp.count.trans_le (small j (by simp))
    · exact ih (fun j hj => small j (List.mem_cons_of_mem _ hj)) v hv

def limit (N : ℕ) := 2*(quantum N + (N^20+2*N)*quantum N)+quantum N

theorem transported {rs : List Stamp} (x : Board s n k es V)
    (eq : es = rs) (ok : Supported p x) :
    Supported p (eq ▸ x : Board s n k rs V) := by
  cases eq
  exact ok

theorem selected (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (room : 2^(n*d) ≤ N) {H : ℕ} {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x)
    (c : Flow.Crop (K hm) s (returned jobs H V) q V)
    (hit : Inventory.select hm u.hn z q pos ok = some c) :
    Tree (limit N) c.f := by
  obtain ⟨nn,hs,_,jl,hl,_⟩ := Meter.actual_sizes u mark room
  have ordered : List.Forall₂ (Fits (cfg n z)) (stamps n u.chunk) jobs := mark.ordered
  have deck : DeckOK N (stamps n u.chunk) := by
    refine ⟨by rw [ordered.length_eq];omega,stamps_fit ordered ?_⟩
    intro j hj
    have := mark.size (by change 257 ≤ n; have := u.hn;omega) j hj
    exact this.trans (Nat.pow_le_pow_left nn _)
  have hw : windows n u.chunk ≤ 2*N := by rwa [← sheets_length]
  simp only [Inventory.select,dite_eq_left u.hs,interval_eq u mark,readCrop_eq] at hit
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [attemptCrop] at h
  split at h
  · contradiction
  · rename_i rs ws cuts
    have hk : windows n u.chunk = ws.length+1 := by rw [← sheets_length,cuts,List.length_cons]
    have eq : stamps n u.chunk = rs ++ ws.flatten := by rw [← sheets_flat,cuts,List.flatten_cons]
    unfold tryCut at h
    obtain ⟨v,run,rfl⟩ := Option.map_eq_some_iff.mp h
    refine compiled_attempt _ _ _ _ _ v run nn hs (by omega)
      (eq ▸ deck) (transported (provision s n u.chunk V hk) eq (initial u hk hs hw deck)) ?_
    unfold limit
    have small : jobs.length + ws.length + 1 ≤ N^20+2*N := by omega
    gcongr

end ThinMatmul.LiveCap.Inventory.Address
