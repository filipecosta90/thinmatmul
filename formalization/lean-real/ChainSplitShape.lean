import ChainSplitOff

/-! Residue reindexing and taking an inverse transpose do not increase
the maximum absolute coefficient, even on the larger rounded array. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
open IntegralAlgebra ReaderSwap ReaderResidue
open scoped Classical
variable {m n d h N u b : ℕ} {s : Bool} {I J : Type}

def Coordinates (b : ℕ) (A : SpareCopies.Iso (E m) I) : Prop :=
  ∀ x : I → E m, (∀ i, H 1 (x i)) → ∀ j, H b (A.f x j) ∧ H b (A.g x j)

theorem Coordinates.copy {A : SpareCopies.Iso (E m) I} (ok : Coordinates b A)
    (J : Type) : Coordinates b (copies J A) :=
  fun x hx j => ok (fun i => x (j.1,i)) (fun i => hx (j.1,i)) j.2

theorem Coordinates.reindex {A : SpareCopies.Iso (E m) I} (ok : Coordinates b A)
    (e : Iso I J) : Coordinates b (ReaderResidue.reindex e A) :=
  fun x hx j => ok (x ∘ e.run) (fun i => hx (e.run i)) (e.undo j)

theorem coordinates (big : 513 ≤ N) (sm : n+1 ≤ 2*N) (s branch : Bool)
    (hn : 0 < n) (hh : 0 < h) (P : Shape N) (dv : P.d ∣ h) (len : P.L = (n+1)*h)
    (ready : ReaderSwap.width s branch n ∣ P.v) :
    Coordinates (N^6) (onShape (E m) s branch hn hh P dv len ready) := by
  obtain ⟨d,L,v,w,hd,t,hL,hv,hw⟩ := P
  change L = _ at len
  subst L
  obtain ⟨a,b,c,f,_⟩ := sizes s big sm
  cases branch with
  | false =>
    change Coordinates (N^6) (ordinarySlots (E m) s hn hd hh dv t w ready)
    unfold ordinarySlots
    apply Coordinates.reindex
    apply Coordinates.copy
    intro x hx j
    have r := ordinary hn hd t x hx j
    exact ⟨r.1.weaken a,r.2.weaken b⟩
  | true =>
    change Coordinates (N^6) (exchangeSlots (E m) s hn hd hh dv t w ready)
    unfold exchangeSlots
    apply Coordinates.reindex
    apply Coordinates.copy
    intro x hx j
    have r := exchange hn hd dv t.rev x hx j
    rw [Nat.mul_one] at r
    exact ⟨r.1.weaken c,r.2.weaken f⟩

def Duo (b : ℕ) (A : SpareCopies.Iso (E m) I) :=
  Entries b A.f ∧ Entries b A.g

theorem bit_delta [DecidableEq I] (i j : I) : Bit (Layer.delta (K:=E m) i j) := by
  unfold Layer.delta
  split <;> simp [Bit]

theorem Coordinates.duo {A : SpareCopies.Iso (E m) I} (ok : Coordinates b A) :
    Duo b A := by
  constructor
  · exact fun i j => (ok _ (fun t => (bit_delta i t).small) j).1.weaken Nat.lt_two_pow_self.le
  exact fun i j => (ok _ (fun t => (bit_delta i t).small) j).2.weaken Nat.lt_two_pow_self.le

theorem trans [DecidableEq I] (l : Schedule I) {f : SpareCopies.Op (E m) I} (h : Entries b f) :
    Entries b (ReaderResidue.transpose l f) := by
  apply Entries.of
  intro i j
  have comm : pairing l (Layer.delta i) (f (Layer.delta j)) =
      pairing l (f (Layer.delta j)) (Layer.delta i) :=
    Panel.total_congr _ (fun _ _ => Lean.Grind.CommSemiring.mul_comm ..)
  unfold ReaderResidue.transpose
  rw [comm,pairing_delta]
  exact h.get _ _

theorem reader (big : 513 ≤ N) (sm : n+1 ≤ 2*N) (s branch : Bool)
    (hn : 0 < n) (hh : 0 < h) (P : Shape N) (dv : P.d ∣ h) (len : P.L = (n+1)*h)
    (ready : ReaderSwap.width s branch n ∣ P.v) :
    Duo (N^6) (readerMatrix (E m) s branch hn hh P dv len ready) := by
  have a := (coordinates (m:=m) big sm s branch hn hh P dv len ready).duo
  unfold readerMatrix
  dsimp only
  split
  · exact ⟨trans _ a.2,trans _ a.1⟩
  exact a

theorem chart (c : Chart I J) {f : SpareCopies.Op (E m) I} (hf : SpareCopies.Linear f)
    (h : Entries b f) : Entries b (c.extend f) := by
  apply Entries.of
  intro i j
  cases e : c.get j with
  | none =>
    rw [c.idle _ _ _ e]
    exact ((bit_delta i j).small).weaken (Nat.one_le_pow _ _ (by decide))
  | some w =>
    rw [c.get_active _ _ _ _ e]
    cases a : c.get i with
    | none =>
      have vanish : c.take (Layer.delta (K:=E m) i) = fun _ => 0 := by
        funext z
        apply ite_eq_right
        intro eq
        rw [← eq,c.left] at a
        contradiction
      rw [vanish,hf.zero]
      exact Height.zero _ _
    | some u =>
      have at_u : c.take (Layer.delta (K:=E m) i) = Layer.delta u := by
        funext z
        have iff : c.put z = i ↔ z = u := by
          constructor
          · intro eq
            rw [← eq,c.left] at a
            exact Option.some.inj a
          intro eq
          exact eq.symm ▸ c.right i _ a
        simp [Chart.take,Layer.delta,iff]
      rw [at_u]
      exact h.get _ _

theorem Duo.lift {A : SpareCopies.Iso (E m) I} (ok : Duo b A) (c : Chart I J) :
    Duo b (c.lift A) := ⟨chart c A.lf ok.1,chart c A.lg ok.2⟩

end ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
