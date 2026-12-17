import StraightTiling

namespace ThinMatmul.Straight
variable {a b c i j k : Nat}

theorem perm_two (p : [i,j].Perm [a,b]) : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have h := p.mem_iff.mp (show i ∈ [i,j] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · have e := List.perm_singleton.mp p.cons_inv
    exact Or.inl ⟨rfl,(List.cons.inj e).1⟩
  have e := List.perm_singleton.mp (p.trans (List.Perm.swap i a [])).cons_inv
  exact Or.inr ⟨rfl,(List.cons.inj e).1⟩

theorem Bilinear.permute {P : MM a b c} (ok : P.Correct)
    (p : [i,j,k].Perm [a,b,c]) :
    ∃ Q : MM i j k, Q.Correct ∧ Q.products = P.products ∧ Q.work ≤ a*c + 3*P.work := by
  obtain ⟨R,r,rp,rw⟩ := flip ok
  obtain ⟨A,x,xp,xw⟩ := transpose ok
  obtain ⟨B,y,yp,yw⟩ := flip x
  obtain ⟨C,z,zp,zw⟩ := transpose r
  obtain ⟨D,g,gp,gw⟩ := flip z
  rw [Nat.mul_comm c a] at zw
  have h := p.mem_iff.mp (show i ∈ [i,j,k] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · rcases perm_two p.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨P,ok,rfl,by omega⟩
    exact ⟨A,x,xp,xw⟩
  · rcases perm_two (p.trans (List.Perm.swap i a [c])).cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨D,g,gp.trans (zp.trans rp),by omega⟩
    exact ⟨B,y,yp.trans xp,Nat.le_trans yw xw⟩
  have q := p.trans ((List.Perm.cons a (List.Perm.swap i b [])).trans (List.Perm.swap i a [b]))
  rcases perm_two q.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨C,z,zp.trans rp,by omega⟩
  exact ⟨R,r,rp,by omega⟩

end ThinMatmul.Straight
