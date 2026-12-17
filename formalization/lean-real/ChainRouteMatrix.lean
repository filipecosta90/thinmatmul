import ChainRouteSite

/-! Recover the entries on the two residue grids after reindexing. -/
namespace ThinMatmul.ReaderResidue.Site
open Lean.Grind ReaderSwap
open Copies (major minor)
universe u
variable {K : Type u} [CommRing K] {N m d h n v w : Nat} {D : Digits N m}
    {k : Fin m} {P : Shape N} {s q : Bool} {I J T : Type}

def oriented [DecidableEq I] (s : Bool) (A : SpareCopies.Iso K I) (x z : I) : K :=
  if s then A.g (MultiTensor.delta z) x else A.f (MultiTensor.delta x) z

theorem flip_delta [DecidableEq I] (x : I) :
    Layer.delta (K:=K) x = MultiTensor.delta x := by
  funext i
  simp [Layer.delta,MultiTensor.delta,eq_comm]

theorem transpose_at [DecidableEq I] (w : Schedule I) (A : SpareCopies.Iso K I) (x z : I) :
    (if s then inverseTranspose w A else A).f (Layer.delta x) z = oriented s A x z := by
  cases s with
  | false => exact congrArg (fun v => A.f v z) (flip_delta x)
  | true =>
    change pairing w (Layer.delta x) (A.g (Layer.delta z)) = A.g (MultiTensor.delta z) x
    have eq : pairing w (Layer.delta x) (A.g (Layer.delta z)) =
        pairing w (A.g (Layer.delta z)) (Layer.delta x) :=
      Panel.total_congr _ (fun _ _ => CommSemiring.mul_comm ..)
    rw [eq,pairing_delta,flip_delta]

theorem point_delta [DecidableEq I] [DecidableEq J] (e : Iso I (T × J))
    (x : I) (a : T) (u : J) (hx : e.run x = (a,u)) :
    (fun y => MultiTensor.delta (K:=K) x (e.undo (a,y))) = MultiTensor.delta u := by
  funext y
  have eq : x = e.undo (a,y) ↔ u = y := by
    constructor
    · intro h
      rw [h,e.right] at hx
      exact (Prod.mk.inj hx).2.symm
    intro h
    rw [← h,← hx,e.left]
  simp only [MultiTensor.delta,eq]

theorem on_copy [DecidableEq I] [DecidableEq J] (e : Iso I (T × J))
    (A : SpareCopies.Iso K J) (x z : I) (a : T) (u t : J)
    (hx : e.run x = (a,u)) (hz : e.run z = (a,t)) :
    oriented s (reindex e.inverse (copies T A)) x z = oriented s A u t := by
  cases s with
  | false =>
    change A.f (fun y => MultiTensor.delta x (e.undo ((e.run z).1,y))) (e.run z).2 = _
    rw [hz]; exact congrArg (fun v => A.f v t) (point_delta e x _ _ hx)
  | true =>
    change A.g (fun y => MultiTensor.delta z (e.undo ((e.run x).1,y))) (e.run x).2 = _
    rw [hx]; exact congrArg (fun v => A.g v u) (point_delta e z _ _ hz)

def ord (hn : 0 < n) {hd : 0 < d} {t : Fin d}
    (r : Fine hd h t) (x : Local s false n) : OrdGrid s n hd h t :=
  (r,x.2,major hn x.1,minor hn x.1)

def ex {hd : 0 < d} {t : Fin d} (dv : d ∣ h)
    (r : Fine hd h t) (x : Local s true n) : ExGrid s n hd h t.rev :=
  (reverseIndex hd dv t r,x.2,x.1)

def diagEntry (K : Type u) [CommRing K] (s q : Bool) (hn : 0 < n)
    {hd : 0 < d} {t : Fin d} (dv : d ∣ h)
    (r : Fine hd h t) (x z : Local s q n) : K := by
  cases q with
  | false => exact oriented s (ordinaryMatrix K s hn hd h t) (ord hn r x) (ord hn r z)
  | true => exact oriented s (exchangeMatrix K s hn hd dv t.rev) (ex dv r x) (ex dv r z)

def mark (hn : 0 < n) {hd : 0 < d} {t : Fin d}
    (hh : 0 < h) (dv : d ∣ h) (ready : Ready s n v)
    (i : Fin w) (j : Fin v) (r : Fine hd h t) (q : Bool) (x : Local s q n) :
    Slot hd t v w ((n+1)*h) :=
  (join (ready q) (block (width_pos hn) (ready q) j) x.1,
    i,(monomial hd hh dv t (n+1)).undo (r,x.2))

theorem ordinary_matrix (hn : 0 < n) {hd : 0 < d} {t : Fin d}
    (hh : 0 < h) (dv : d ∣ h) (ready : Ready s n v)
    (i : Fin w) (j : Fin v) (r : Fine hd h t) (x z : Local s false n) :
    oriented s (ordinarySlots K s hn hd hh dv t w (ready false))
      (mark hn hh dv ready i j r false x) (mark hn hh dv ready i j r false z) =
    diagEntry K s false hn dv r x z := by
  let a := arrange hd hh dv t n w (Nat.mul_pos (Nat.succ_pos _) hn) (ready false)
  let e := a.thenDo (toOrdinary s hn hd t h v w)
  let b := block (width_pos hn) (ready false) j
  have eq (y : Local s false n) :
      e.run (mark hn hh dv ready i j r false y) = ((i,b),ord hn r y) := by
    have he := block_join (width_pos hn) (ready false) b y.1
    have hm := digit_join (width_pos hn) (ready false) b y.1
    simp only [e,a,mark,Iso.thenDo,arrange,splitIndex,toOrdinary,ord,Iso.right]
    exact Prod.ext (Prod.ext rfl he) (Prod.ext rfl (Prod.ext rfl
      (Prod.ext (congrArg (major hn) hm) (congrArg (minor hn) hm))))
  exact on_copy e _ _ _ _ _ _ (eq x) (eq z)

theorem exchange_matrix (hn : 0 < n) {hd : 0 < d} {t : Fin d}
    (hh : 0 < h) (dv : d ∣ h) (ready : Ready s n v)
    (i : Fin w) (j : Fin v) (r : Fine hd h t) (x z : Local s true n) :
    oriented s (exchangeSlots K s hn hd hh dv t w (ready true))
      (mark hn hh dv ready i j r true x) (mark hn hh dv ready i j r true z) =
    diagEntry K s true hn dv r x z := by
  let a := arrange hd hh dv t n w (width_pos (second := s) (branch := true) hn) (ready true)
  let e := a.thenDo (toExchange s n hd dv t v w)
  let b := block (width_pos hn) (ready true) j
  have eq (y : Local s true n) :
      e.run (mark hn hh dv ready i j r true y) = ((i,b),ex dv r y) := by
    simp [e,a,mark,b,Iso.thenDo,arrange,splitIndex,toExchange,ex,Iso.right]
    rfl
  exact on_copy e _ _ _ _ _ _ (eq x) (eq z)


theorem grid (a : Site D k P) (l : D.Labels)
    (i : Fin P.w) (j : Fin P.v) (r : a.Residue) (q : Bool) (x z : Row D k q) :
    a.action (Layer.delta (K:=K) (a.cell l i j r q x)) (a.cell l i j r q z) =
      diagEntry K (D.second k) q (D.pos k) a.div r x z := by
  rw [a.diagonal]
  unfold readerMatrix
  dsimp only
  rw [transpose_at]
  obtain ⟨d,L,v,w,hd,t,hL,hv,hw⟩ := P
  obtain ⟨h,hh,dv,len,ready⟩ := a
  change L = _ at len
  subst L
  cases q
  · exact ordinary_matrix (D.pos k) hh dv ready i j r x z
  · exact exchange_matrix (D.pos k) hh dv ready i j r x z

theorem absent (a : Site D k P) (l : D.Labels)
    (i : Fin P.w) (j : Fin P.v) (r : a.Residue)
    (x : Row D k (!(D.second k))) (z : Row D k (D.second k)) :
    a.action (Layer.delta (K:=K) (a.cell l i j r _ x)) (a.cell l i j r _ z) = 0 := by
  let u := a.cell l i j r _ x
  let v := a.cell l i j r _ z
  have h : u.1 ≠ v.1 := by
    intro e
    have := congrArg (fun f : D.Labels => (f k).fst) e
    simp [u,v,cell,flag] at this
  have miss : Window.part (I:=Window.Point (D:=D) (fun _ => P))
      (Layer.delta (K:=K) u) v.1 = fun _ => 0 := by
    funext t
    apply ite_eq_right
    intro eq
    have ne := congrArg Sigma.fst eq.symm
    exact h ne
  change (a.diag K v.1).f (Window.part (Layer.delta u) v.1) v.2 +
    a.spill (Layer.delta u) v = _
  rw [miss,(a.diag K v.1).lf.zero,AddCommMonoid.zero_add]
  have e : (v.1 k).fst ≠ !(D.second k) := by simp [v,cell,flag]
  simp only [spill,e,ite_false]

end ThinMatmul.ReaderResidue.Site
