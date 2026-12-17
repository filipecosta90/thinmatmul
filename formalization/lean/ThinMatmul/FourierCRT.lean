import ThinMatmul.Fourier

/-!
# Chinese remaindering of coprime Fourier factors

The two residue coordinates reorder the complete evaluation schedule.
The tensor identity therefore holds on arbitrary arrays, not only
products of one-dimensional inputs.
-/

namespace ThinMatmul.Fourier
open Lean.Grind ThinMatmul.Panel ThinMatmul.SpareCopies
universe u
variable {m n : Nat} {K : Type u} [CommRing K] {ζ η : K}

def residues (hm : 0 < m) (hn : 0 < n) (i : Fin (m*n)) : Fin m × Fin n :=
  (⟨i.val % m,Nat.mod_lt _ hm⟩,⟨i.val % n,Nat.mod_lt _ hn⟩)

theorem sub_dvd {i j : Nat} (h : i % n = j % n) : n ∣ i - j := by
  have d : i-j = n*(i/n) - n*(j/n) := by
    have a := Nat.mod_add_div i n
    have b := Nat.mod_add_div j n
    omega
  rw [d]
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

theorem residues_inj (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n) :
    Function.Injective (residues hm hn) := by
  have step (i j : Fin (m*n)) (e : residues hm hn i = residues hm hn j) :
      i.val ≤ j.val := by
    have d := co.mul_dvd_of_dvd_of_dvd
      (sub_dvd (congrArg Fin.val (congrArg Prod.fst e)))
      (sub_dvd (congrArg Fin.val (congrArg Prod.snd e)))
    have l : i.val - j.val < m*n := by omega
    have f := (Nat.mod_eq_of_lt l).symm.trans (Nat.mod_eq_zero_of_dvd d)
    omega
  intro i j e
  exact Fin.ext (Nat.le_antisymm (step i j e) (step j i e.symm))

theorem residues_perm (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n) :
    ((List.finRange (m*n)).map (residues hm hn)).Perm
      ((Schedule.fin m).pair (Schedule.fin n)).entries := by
  apply onto
  · rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_finRange _).imp (fun ne h => ne (residues_inj hm hn co h))
  · exact fun _ _ => Schedule.covers _ _
  · rw [List.length_map,List.length_finRange]
    change _ = Schedule.size _
    rw [Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]

theorem residues_onto (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (x : Fin m × Fin n) : ∃ i, residues hm hn i = x := by
  have e := (residues_perm hm hn co).symm.subset (Schedule.covers _ x)
  obtain ⟨i,_,h⟩ := List.mem_map.mp e
  exact ⟨i,h⟩

theorem residues_sum (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (f : Fin m × Fin n → K) :
    total (List.finRange (m*n)) (fun i => f (residues hm hn i)) =
      total (List.finRange m) (fun i => total (List.finRange n) (fun j => f (i,j))) := by
  rw [← total_map,total_perm _ (residues_perm hm hn co)]
  change total ((List.finRange m).flatMap fun i => (List.finRange n).map (i, ·)) f = _
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,total_append,total_map,total_cons,ih]

theorem periodic (hz : ζ ^ n = 1) (k : Nat) : ζ ^ k = ζ ^ (k%n) := by
  calc
    _ = ζ ^ (k%n + n*(k/n)) := congrArg (ζ ^ ·) (Nat.mod_add_div k n).symm
    _ = _ := by rw [Semiring.pow_add,pow_mul,hz,Semiring.one_pow,Semiring.mul_one]

theorem residues_power (hz : ζ ^ n = 1) (i j : Nat) :
    ζ ^ (i*j) = ζ ^ ((i%n)*(j%n)) := by
  rw [periodic hz (i*j),Nat.mul_mod,← periodic hz ((i%n)*(j%n))]

theorem prod_order (hz : ζ ^ m = 1) (he : η ^ n = 1) :
    (ζ * η) ^ (m*n) = 1 := by
  rw [CommSemiring.mul_pow,pow_mul,hz,Nat.mul_comm m n,pow_mul,he,
    Semiring.one_pow,Semiring.one_pow,Semiring.one_mul]

theorem crt (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (hz : ζ ^ m = 1) (he : η ^ n = 1)
    (x : Fin m × Fin n → K) (i : Fin (m*n)) :
    F (ζ * η) (x ∘ residues hm hn) i =
      kron (F ζ) (F η) x (residues hm hn i) := by
  let r := residues hm hn i
  let g := fun j : Fin m × Fin n => entry ζ r.1 j.1 * (entry η r.2 j.2 * x j)
  refine Eq.trans ?_ ((residues_sum hm hn co g).trans ?_)
  · apply total_congr
    intro j _
    change (ζ * η) ^ (i.val*j.val) * x (residues hm hn j) = g (residues hm hn j)
    rw [CommSemiring.mul_pow,residues_power hz,residues_power he,Semiring.mul_assoc]
    rfl
  · apply total_congr
    intro j _
    exact (through_total _ _ (fun v => entry ζ r.1 j * v) (Semiring.left_distrib _)).symm

end ThinMatmul.Fourier
