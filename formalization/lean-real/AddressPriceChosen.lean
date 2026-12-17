import AddressPriceScripts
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
variable {m s n k d N p b c : ℕ} {j : Job} {a : RunClock.Config}
  {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


namespace Build
attribute [local csimp] Computed.Storage.returned_compiled

/-- Generate the initial program from the two endpoint powers, with no
trace, chart or prior address table as input. -/
def load (V : Dots) (l : List ℕ) (eq : windows n l = k+1)
    (hs : s ≤ 2*N) (hk : windows n l ≤ 2*N) (h : DeckOK N (stamps n l)) :
    Supported (quantum N) (provision s n l V eq) := by
  intro i
  constructor
  · exact ((show Code (Equiv.refl _) 1 from .id _).pairing
      (numeral_banks n hs hk)).up (by unfold quantum reserve; omega)
  · have sc := cell_le hs
    apply Code.up
      (((show Code (Equiv.refl _) 1 from .id _).both (.swap ..)).seq
        (((show Code (Equiv.refl _) 1 from .id _).both
          ((show Code (pop (n:=n) (s:=s) (k:=k) (es:=stamps n l)) (cells s)
            from .initial ..).inv.seq (.cast _))).seq
          ((show Code (Equiv.prodAssoc ..) 1 from .assoc ..).seq
            ((show Code (Equiv.refl _) 1 from .id _).pairing
              (((numeral_banks n hs hk).pairing (numeral_pending n hs hk h)).seq (.fin _))))))
    unfold quantum reserve; omega

def transport {rs : List Stamp} (x : Board s n k es V)
    (eq : es = rs) (ok : Supported p x) :
    Supported p (eq ▸ x : Board s n k rs V) := by
  cases eq
  exact ok

variable {hm : 0 < m} {x : Pools}

def Actual (z : Adaptive) (q : Plan s jobs F G) (n N : ℕ) (V : Dots) :=
  ∃ d, ∃ u : Site n d s jobs V, Marked (cfg n z) u.chunk q ∧ 2^(n*d) ≤ N

theorem bounds (hs : 0 < s) (verified : Actual z q n N V) :
    n ≤ N ∧ s ≤ 2*N ∧ jobs.length+1 ≤ N^20 ∧
    windows n (interval hs F G) ≤ 2*N ∧ DeckOK N (stamps n (interval hs F G)) := by
  obtain ⟨d,u,mark,room⟩ := verified
  obtain ⟨nn,ks,_,jl,hl,_⟩ := Meter.actual_sizes u mark room
  have ordered : List.Forall₂ (Fits (cfg n z)) (stamps n u.chunk) jobs := mark.ordered
  rw [interval_eq u mark]
  refine ⟨nn,ks,jl,by rwa [← sheets_length],by rw [ordered.length_eq];omega,stamps_fit ordered ?_⟩
  intro j hj
  have := mark.size (by change 257 ≤ n; have := u.hn;omega) j hj
  exact this.trans (Nat.pow_le_pow_left nn _)

/-- The existential site proof is erased. Data arguments are only the
same clock configuration, plan and input shape used in the selector. -/
def selected (hn : 513 ≤ n) (verified : Actual z q n N V)
    {H : ℕ} (pos : 0 < H) (ok : Pooled jobs H V x)
    (c : Flow.Crop (K hm) s (returned jobs H V) q V)
    (hit : Inventory.select hm hn z q pos ok = some c) :
    Scripts (limit N) c.f := by
  have hs : 0 < s := by obtain ⟨_,u,_⟩ := verified; exact u.hs
  have dat := bounds hs verified
  have nn := dat.1
  have ks := dat.2.1
  have jl := dat.2.2.1
  have hw := dat.2.2.2.1
  have deck := dat.2.2.2.2
  simp only [Inventory.select,dite_eq_left hs,readCrop_eq] at hit
  obtain ⟨p,h,rfl⟩ := recover hit
  rw [attemptCrop] at h
  split at h
  · contradiction
  · rename_i rs ws cuts
    have hk : windows n (interval hs F G) = ws.length+1 := by
      rw [← sheets_length,cuts,List.length_cons]
    have eq : stamps n (interval hs F G) = rs ++ ws.flatten := by
      rw [← sheets_flat,cuts,List.flatten_cons]
    unfold tryCut at h
    obtain ⟨v,run,rfl⟩ := recover h
    refine assemble _ _ _ _ _ v run nn ks (by omega)
      (eq ▸ deck) (transport (provision s n _ V hk) eq (load V _ hk ks hw deck)) ?_
    unfold limit
    have small : jobs.length + ws.length + 1 ≤ N^20+2*N := by omega
    gcongr

end Build

end ThinMatmul.LiveCap.Inventory.Address
