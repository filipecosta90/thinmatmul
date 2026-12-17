import StraightFront

namespace ThinMatmul.Straight
open Panel DisjointRecovery Universal
variable {n Q s : Nat} (B : Batch Q s n)

theorem right_cost (g : B.Ready) : Can (6000000004*(Q*s*s)) (right B) := by
  intro A r y z h
  have out : ∀ k j m, r (fun a => routing B (y a) k j m) := by
    intro k j m
    simp only [routing,route]
    split <;> first | exact z | exact h _
  let f := fun a k => feed (short B) (routing B (y a) k) B.C
  have first := Spent.each (r:=r) (n:=(extra B.alpha B.d).length*(short B).length)
    (store B) (fun k u => ∀ t ∈ extra B.alpha B.d, u (fun a => f a k t))
    (fun _ _ _ rs p i hi => rs (p i hi)) (by
      intro k _ u up
      refine Spent.each _ (fun i v => v (fun a => f a k i))
        (fun _ _ _ uv w => uv w) ?_
      intro i _ _ uv
      exact Spent.total (short B) (fun a j =>
          if free i = compl (B.C j) then routing B (y a) k j i else 0)
        (uv (up z)) (fun j _ => uv (up (by split <;> first | exact z | exact out _ _ _))))
  have next : Spent r ((store B).length * ((extra B.alpha B.d).length*(short B).length) +
      3000000001*(store B).length*B.alpha.size^B.d)
      (fun u => Available u (fun a => right B (y a))) := by
    refine first.seq ?_
    intro u up p
    refine (back B.alpha B.nd g.large (ready_d g).1 (store B) (ready_d g).2 f (up z) p).post ?_
    intro v keep p i
    obtain ⟨hk,_⟩ := key_mem B i
    change v (fun a => yVal B (y a) ((keys B).get i))
    generalize (keys B).get i = t at *
    rcases t with ⟨k,t|⟨j,m,r⟩⟩
    · have eq := fun a => feed_correct B.alpha B.nd (short B) (routing B (y a) k) B.C B.half t
      exact (funext eq) ▸ p k hk t
    exact keep (up (out k m _))
  refine next.relax ?_
  rw [short,indices_size,← B.many,g.full]
  have a := Nat.mul_le_mul_right (s*s) (Nat.mul_le_mul_left 3000000001 g.storage_length.2)
  have b := g.feed
  unfold store
  grind

theorem signed {A I : Type} {r : Bank A} (x : A → I → Int)
    (z : r (fun _ => 0)) (f : Form I)
    (h : ∀ i ∈ reads f, ∀ s, Contains r s →
      Spent s 1 (fun u => u (fun a => x a i))) :
    Spent r (f.cost + (reads f).length) (fun s => s (fun a => linear (x a) f)) := by
  induction f generalizing r with
  | zero => exact Spent.pure z
  | read i => exact h i List.mem_cons_self _ (fun x => x)
  | add f g ih jh =>
    rw [reads,List.length_append,Form.cost]
    have e : f.cost + g.cost + 1 + ((reads f).length + (reads g).length) =
        (f.cost+(reads f).length) + ((g.cost+(reads g).length)+1) := by omega
    rw [e]
    refine (ih z (fun i t => h i (List.mem_append_left _ t))).seq ?_
    intro s up p
    refine (jh (r:=s) (up z) (fun i t _ k => h i (List.mem_append_right _ t) _ (up.trans k))).seq ?_
    exact fun _ keep q => Spent.add (keep p) q
  | sub f g ih jh =>
    rw [reads,List.length_append,Form.cost]
    have e : f.cost + g.cost + 1 + ((reads f).length + (reads g).length) =
        (f.cost+(reads f).length) + ((g.cost+(reads g).length)+1) := by omega
    rw [e]
    refine (ih z (fun i t => h i (List.mem_append_left _ t))).seq ?_
    intro s up p
    refine (jh (r:=s) (up z) (fun i t _ k => h i (List.mem_append_right _ t) _ (up.trans k))).seq ?_
    exact fun _ keep q => Spent.sub (keep p) q

end ThinMatmul.Straight
