import StraightPowers

namespace ThinMatmul.Straight
open FiniteFormula (grid grid_nd)
variable {I : Type} {a b c d e f i j k : Nat}

namespace Add

def plus : Add Bool Unit :=
  ⟨[(false,some (.inl false),some (.inl true))],fun _ => some (.inr 0)⟩

theorem plus_eval (x : Input Bool) : plus.eval x () = x false + x true := by
  simp [plus,eval,step,read]

def addTerm (P : Add I Unit) (i : I) : Add I Unit :=
  let T := P.attach plus (fun b => if b then P.out () else some (.inl i))
  ⟨T.gates,fun _ => T.out (.inr ())⟩

theorem addTerm_eval (P : Add I Unit) (i : I) (x : Input I) :
    (P.addTerm i).eval x () = x i + P.eval x () := by
  change (P.attach plus (fun b => if b then P.out () else some (.inl i))).eval x (.inr ()) = _
  rw [attach_eval,Sum.elim_inr,plus_eval]
  rfl

def totalCode : List I → Add I Unit
  | [] => ⟨[],fun _ => none⟩
  | i::l => (totalCode l).addTerm i

@[simp] theorem totalCode_size (l : List I) : (totalCode l).gates.length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [totalCode,addTerm,attach_size,ih]
    rfl

theorem totalCode_eval (l : List I) (x : Input I) :
    (totalCode l).eval x () = (l.map x).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [totalCode,addTerm_eval,ih,List.map_cons,List.sum_cons]

end Add

namespace Bilinear

def directCode (a b c : Nat) : MM a b c :=
  package ((grid a c).pair (Schedule.fin b))
    (Dense.distinct_pair _ _ grid_nd (List.nodup_finRange _))
    ⟨[],fun t => some (.inl (t.1.1,t.2))⟩
    ⟨[],fun t => some (.inl (t.2,t.1.2))⟩
    (((Add.totalCode (List.finRange b)).par (grid a c)).route id (fun i => (i,())))

instance direct_eq (a b c : Nat) : DecidableEq (directCode a b c).W :=
  inferInstanceAs (DecidableEq (Grid a c × Fin b))

theorem directCode_spec (a b c : Nat) :
    let Q := directCode a b c
    Q.Correct ∧ Q.products = a*c*b ∧ Q.x.gates.length = 0 ∧
      Q.y.gates.length = 0 ∧ Q.z.gates.length = a*c*b := by
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · intro X Y o
    simp only [directCode,package_eval,Add.route_eval,Add.par_eval,Add.totalCode_eval]
    rfl
  · simp [directCode,package,products]
  · simp [directCode,package]

def tileCode (P : MM d e f)
    (hd : 0<d) (hf : 0<f) (rows : i ≤ a*d) (inner : j ≤ b*e) (cols : k ≤ c*f) : MM i j k :=
  ((directCode a b c).tensorCode P hd hf).cropCode rows inner cols

theorem tileCode_spec (P : MM d e f) (ok : P.Correct)
    (hd : 0<d) (hf : 0<f) (rows : i ≤ a*d) (inner : j ≤ b*e) (cols : k ≤ c*f) :
    let Q := P.tileCode hd hf rows inner cols
    Q.Correct ∧ Q.products = (a*c*b)*P.products ∧ Q.work = (a*c*b)*(P.work + d*f) := by
  obtain ⟨h,a₀,x,y,z⟩ := directCode_spec a b c
  obtain ⟨g,cnt,t⟩ := (directCode a b c).tensorCode_spec P h ok hd hf
  obtain ⟨v,e₁,e₂⟩ := cropCode_spec _ g rows inner cols
  rw [a₀] at cnt t
  rw [x,y,z,Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at t
  exact ⟨v,e₁.trans cnt,e₂.trans (t.trans (by rw [Nat.left_distrib];ac_rfl))⟩

end Bilinear
end ThinMatmul.Straight
