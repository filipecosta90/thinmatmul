import RawRepairBasis

/-! Metred selector updates. Runtime compares the queried index with the
destination of one repair. Only the selected child is queried further. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U J : Type} {M H : ℕ}

def equal : ℕ → ℕ → Bool × ℕ
  | 0,0 => (true,4)
  | 0,_+1 | _+1,0 => (false,4)
  | i+1,j+1 => let a := equal i j; (a.1,a.2+4)

theorem equal_ok (i j : ℕ) : ((equal i j).1 = true ↔ i = j) ∧
    (equal i j).2 ≤ 4*(i+1) := by
  induction i generalizing j with
  | zero => cases j <;> simp [equal]
  | succ i ih =>
    cases j with
    | zero => simp [equal]
    | succ j =>
      obtain ⟨e,h⟩ := ih j
      exact ⟨e.trans (by simp), by change (equal i j).2+4 ≤ _;omega⟩

def stride (M : ℕ) := 256*(M+1)
theorem step_size (M : ℕ) : 8 ≤ stride M := by unfold stride;omega

theorem spent_mono {x y : ℕ} (t H : ℕ) (h : x ≤ y) :
    spent t H x ≤ spent t H y :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem work_cons {I J : Type} (r : PacketPeeling.Repair I J) (l : List (PacketPeeling.Repair I J)) :
    work (r::l) = r.sources.length+1+work l := rfl

def repairs {n t N : ℕ} (A : Bank K U) (steps : List (PacketPeeling.Repair (Fin N) J))
    (X : (U → K) → Fin N → K) (Z : (U → K) → J → K)
    (hx : ∀ i, Has A (fun x => X x i)) (hz : ∀ j, Has A (fun x => Z x j))
    (v : RawCode A.N t) (xi : ∀ i, Address (hx i).val n) (zj : ∀ j, Address (hz j).val n)
    (size : N ≤ 4*M) (room : n+stride M*work steps ≤ H) :
    let p := Computed.run A steps X Z hx hz
    Ready p (spent t H (work steps)) (stride M*work steps) ×
      (∀ i, Address (p.out i).val (n+stride M*work steps)) := by
  match steps with
  | [] =>
    rw [Computed.run]
    exact ⟨⟨v.widen (by simp [spent,work]),(same A).relax (Nat.zero_le _)⟩,
      fun i => (xi i).relax (Nat.le_add_right ..)⟩
  | r::steps =>
    rw [work_cons,Nat.mul_add (stride M)] at room
    rw [Computed.run]
    have str : 8*r.sources.length ≤ stride M*r.sources.length :=
      Nat.mul_le_mul_right _ (step_size _)
    have rs : stride M*(r.sources.length+1) = stride M*r.sources.length+stride M :=
      Nat.mul_succ .. 
    let Y := fun x => update (X x) r.dst (Z x r.check - (r.sources.map (X x)).sum)
    let p := Computed.subtract_list A _ X (hz r.check) hx r.sources
    let hy (i : Fin N) : Has p.after (fun x => Y x i) := by
      by_cases hit : i = r.dst
      · exact ⟨p.out.val,fun x => by simpa only [Y,update,hit,↓reduceIte] using p.out.property x⟩
      · exact ⟨(p.old _ (hx i)).val,fun x => by simpa only [Y,update,hit,↓reduceIte] using (p.old _ (hx i)).property x⟩
    let u := subs A _ X (hz r.check) hx r.sources v (zj r.check) xi (H:=H) (by omega)
    let next (i : Fin N) : Address (hy i).val (n+stride M*(r.sources.length+1)) := by
      obtain ⟨eq,h⟩ := equal_ok i.val r.dst.val
      have b : n+8*r.sources.length+((equal i.val r.dst.val).2+8) ≤
          n+stride M*(r.sources.length+1) := by
        have : 4*(i.val+1)+8 ≤ stride M := by unfold stride;omega
        omega
      if hit : (equal i.val r.dst.val).1 then
        have e := Fin.ext (eq.mp hit)
        exact ((u.2.charge _).relax b).replace (by simp [hy,e,p])
      else
        have e : i ≠ r.dst := fun a => hit (eq.mpr (congrArg Fin.val a))
        let z := u.1.saved _ (hx i) n (xi i)
        exact ((z.charge _).relax b).replace (by simp [hy,e,p])
    let check := fun j => (u.1.saved _ (hz j) n (zj j)).relax
      (m:=n+stride M*(r.sources.length+1)) (by omega)
    let a := repairs p.after steps Y Z hy (fun j => p.old _ (hz j)) u.1.code next check size (by omega)
    refine ⟨⟨a.1.code.widen ?_,(together u.1.saved a.1.saved).relax ?_⟩,
      fun i => (a.2 i).relax ?_⟩
    · rw [spent_join,work_cons]; exact spent_mono _ _ (by omega)
    · rw [work_cons,Nat.mul_add (stride M) _ (work steps)];omega
    · rw [work_cons,Nat.mul_add (stride M) _ (work steps)];omega

end ThinMatmul.RawPort.Repair
