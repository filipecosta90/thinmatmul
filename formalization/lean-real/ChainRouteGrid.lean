import ChainRouteRelease

/-! Both diagonal blocks preserve the passive copy, the block of the
shared index and the fine residue, also for the inverse transpose. -/
namespace ThinMatmul.ReaderResidue.Site
open Lean.Grind ReaderSwap
open Copies (major minor)
universe u
variable {K : Type u} [CommRing K] {N m d h n v w : Nat} {D : Digits N m}
    {k : Fin m} {P : Shape N} {s q : Bool} {I J T : Type} {hd : 0 < d} {t : Fin d}

theorem miss_delta [DecidableEq I] (e : Iso I (T × J))
    (x : I) (a b : T) (u : J) (hx : e.run x = (a,u)) (ne : a ≠ b) :
    (fun y => MultiTensor.delta (K:=K) x (e.undo (b,y))) = fun _ => 0 := by
  funext y
  apply ite_eq_right
  intro hit
  rw [hit,e.right] at hx
  exact ne (Prod.mk.inj hx).1.symm

theorem copy_hit [DecidableEq I] [DecidableEq J] (e : Iso I (T × J))
    (A : SpareCopies.Iso K J) (x z : I) (a b : T) (u t : J)
    (hx : e.run x = (a,u)) (hz : e.run z = (b,t))
    (nz : oriented s (reindex e.inverse (copies T A)) x z ≠ 0) :
    a = b ∧ oriented s A u t ≠ 0 := by
  have eq : a = b := by
    apply Classical.byContradiction
    intro ne
    apply nz
    cases s with
    | false =>
      change A.f (fun y => MultiTensor.delta x (e.undo ((e.run z).1,y))) (e.run z).2 = 0
      rw [hz]; exact congrFun ((congrArg A.f (miss_delta e x a b u hx ne)).trans A.lf.zero) t
    | true =>
      change A.g (fun y => MultiTensor.delta z (e.undo ((e.run x).1,y))) (e.run x).2 = 0
      rw [hx]; exact congrFun ((congrArg A.g (miss_delta e z b a t hz (Ne.symm ne))).trans A.lg.zero) u
  subst b
  exact ⟨rfl,fun h => nz ((on_copy e A x z a u t hx hz).trans h)⟩

theorem ordinary_hit (hn : 0 < n) (x z : OrdGrid s n hd h t)
    (nz : oriented s (ordinaryMatrix K s hn hd h t) x z ≠ 0) :
    x.1 = z.1 := by
  apply Classical.byContradiction
  intro ne
  apply nz
  cases s with
  | false =>
    let A := ordinaryMatrix K false hn hd h t
    refine Eq.trans ?_ (congrFun A.lf.zero z)
    change (ordinaryIso K false hn hd h t).run _ z = (ordinaryIso K false hn hd h t).run _ z
    rw [ordinary_run,ordinary_run]
    have eq : fillChild hd t (MultiTensor.delta (K:=K) x) z.1 =
        fillChild (s:=false) (n:=n) hd (h:=h) t (fun _ => (0:K)) z.1 := by
      apply Subtype.ext
      funext i j l
      simp [fillChild,MultiTensor.delta,Prod.ext_iff,ne]
    rw [eq]
  | true =>
    let A := ordinaryMatrix K true hn hd h t
    refine Eq.trans ?_ (congrFun A.lg.zero x)
    have eq : fillParent hn hd t (MultiTensor.delta (K:=K) z) x.1 =
        fillParent (s:=true) hn hd (h:=h) t (fun _ => (0:K)) x.1 := by
      apply Subtype.ext
      funext i l
      simp [fillParent,MultiTensor.delta,Prod.ext_iff,Ne.symm ne]
    exact congrArg (fun z => (firstInv hn z).val x.2.1 x.2.2.1 x.2.2.2.val) eq

theorem exchange_hit (hn : 0 < n) (dv : d ∣ h) (x z : ExGrid s n hd h t)
    (nz : oriented s (exchangeMatrix K s hn hd dv t) x z ≠ 0) :
    x.1 = z.1 := by
  apply Classical.byContradiction
  intro ne
  apply nz
  cases s with
  | false =>
    refine (PackedBranch.Parallel.exchange_run K hn dv x z).trans ?_
    simp [MultiTensor.delta,Prod.ext_iff,ne]
  | true =>
    let A := exchangeMatrix K true hn hd dv t
    refine Eq.trans ?_ (congrFun A.lg.zero x)
    change (exchangeIso K true hn hd dv t).undo _ x = (exchangeIso K true hn hd dv t).undo _ x
    rw [exchange_undo,exchange_undo]
    have eq : (fun i : Grid (a1 true n) (n+1) =>
        MultiTensor.delta (K:=K) z (x.1,i.2,i.1)) = (fun _ => 0) := by
      funext i
      simp [MultiTensor.delta,Prod.ext_iff,Ne.symm ne]
    rw [eq]

theorem mark_hit (hn : 0 < n) (hh : 0 < h) (dv : d ∣ h) (ready : Ready s n v)
    (i i' : Fin w) (j j' : Fin v) (r r' : Fine hd h t) (q : Bool)
    (x z : Local s q n)
    (nz : oriented s (match q with
       | false => ordinarySlots K s hn hd hh dv t w (ready false)
       | true => exchangeSlots K s hn hd hh dv t w (ready true))
       (mark hn hh dv ready i j r q x) (mark hn hh dv ready i' j' r' q z) ≠ 0) :
    i = i' ∧ block (width_pos hn) (ready q) j = block (width_pos hn) (ready q) j' ∧ r = r' := by
  cases q with
  | false =>
    let a := arrange hd hh dv t n w (Nat.mul_pos (Nat.succ_pos _) hn) (ready false)
    let e := a.thenDo (toOrdinary s hn hd t h v w)
    let b := block (width_pos hn) (ready false)
    have eq (i : Fin w) (j : Fin v) (r : Fine hd h t) (y : Local s false n) :
        e.run (mark hn hh dv ready i j r false y) = ((i,b j),ord hn r y) := by
      have he := block_join (width_pos hn) (ready false) (b j) y.1
      have hm := digit_join (width_pos hn) (ready false) (b j) y.1
      simp only [e,a,mark,Iso.thenDo,arrange,splitIndex,toOrdinary,ord,Iso.right]
      exact Prod.ext (Prod.ext rfl he) (Prod.ext rfl (Prod.ext rfl
        (Prod.ext (congrArg (major hn) hm) (congrArg (minor hn) hm))))
    obtain ⟨p,non⟩ := copy_hit (s:=s) e (ordinaryMatrix K s hn hd h t)
      _ _ _ _ _ _ (eq i j r x) (eq i' j' r' z) nz
    exact ⟨(Prod.mk.inj p).1,(Prod.mk.inj p).2,ordinary_hit hn _ _ non⟩
  | true =>
    let a := arrange hd hh dv t n w (width_pos (second := s) (branch := true) hn) (ready true)
    let e := a.thenDo (toExchange s n hd dv t v w)
    let b := block (width_pos hn) (ready true)
    have eq (i : Fin w) (j : Fin v) (r : Fine hd h t) (y : Local s true n) :
        e.run (mark hn hh dv ready i j r true y) = ((i,b j),ex dv r y) := by
      simp [e,a,mark,b,Iso.thenDo,arrange,splitIndex,toExchange,ex,Iso.right]
      rfl
    obtain ⟨p,non⟩ := copy_hit (s:=s) e (exchangeMatrix K s hn hd dv t.rev)
      _ _ _ _ _ _ (eq i j r x) (eq i' j' r' z) nz
    have rev : r.val.rev = r'.val.rev := congrArg Subtype.val (exchange_hit hn dv _ _ non)
    exact ⟨(Prod.mk.inj p).1,(Prod.mk.inj p).2,Subtype.ext (by simpa using congrArg Fin.rev rev)⟩

end ThinMatmul.ReaderResidue.Site
