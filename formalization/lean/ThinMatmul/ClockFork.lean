import ThinMatmul.ClockJob
import ThinMatmul.DenseNetwork
import ThinMatmul.RunClockSchedule

/-!
# Keeping the root positions fixed until the end of a block

Only the ordered list of the surviving shapes is prescribed at the
end. For any rank at a batch, the child has the same multiset of
shapes as the prototype. The next job can be run on this actual
child, with no intermediate permutation of roots.
-/
namespace ThinMatmul.ClockPlan
open MultiState PackedBranch
open Interpolate (Reorders)
open PackedHistory (Rank)
variable {s l t : Nat} {j : Job} {jobs : List Job} {A B : List Shape} {F G : Shapes s}

theorem perm_join {D : Type} (π : Split s l t) (f : Fin l → D) (g : Fin t → D) :
    (List.ofFn (π.join f g)).Perm (List.ofFn f ++ List.ofFn g) := by
  let S := (Schedule.fin l).either (Schedule.fin t)
  have inj : Function.Injective π.pos :=
    fun i k eq => (π.at_pos i).symm.trans ((congrArg π.read eq).trans (π.at_pos k))
  have nd : (S.entries.map π.pos).Nodup :=
    List.Pairwise.map π.pos (fun _ _ ne eq => ne (inj eq))
      (Dense.distinct_sum _ _ (List.nodup_finRange _) (List.nodup_finRange _))
  have perm : (List.finRange s).Perm (S.entries.map π.pos) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr
    exact fun x => ⟨fun _ => List.mem_map.mpr ⟨π.read x,S.covers _,π.at_read _⟩,
      fun _ => List.mem_finRange _⟩
  have p := perm.map (π.join f g)
  rw [list_of_range] at p
  simp only [S,Schedule.either,Schedule.fin,List.map_append,
    list_of_range,List.map_ofFn] at p
  change (List.ofFn _).Perm (List.ofFn (π.first (π.join f g)) ++
    List.ofFn (π.last (π.join f g))) at p
  simpa using p

theorem perm_next (a : Layout s j) (h : Rank j.batch) :
    (List.ofFn (a.next h)).Perm (List.ofFn a.finish) := by
  simp only [Layout.next,Layout.finish,Layout.axes,orient_shape,← List.map_ofFn]
  apply List.Perm.map
  refine (perm_join ..).trans ((List.Perm.append_right _ ?_).trans (perm_join ..).symm)
  let f := fun i : Fin 4 => (⟨j.a+1,Interpolate.sourceLength j.a j.b j.c i,
    Interpolate.targetLength j.a j.b j.c i,if decide (i=3) then .y else .z⟩ : Shape)
  have eq := (rearrangement a.active h).map f
  rw [List.map_ofFn,List.map_ofFn] at eq
  exact eq

theorem root_order (h : (List.ofFn F).Perm (List.ofFn G)) :
    ∃ π, Reorders π ∧ F = G ∘ π := by
  obtain ⟨p,e,r⟩ := Interpolate.lift_perm G h.symm (List.finRange s) (list_of_range _)
  have len : s = p.length := (e.length_eq.trans List.length_finRange).symm
  let π := fun i : Fin s => p.get (Fin.cast len i)
  have eq : (List.finRange s).map π = p := (list_of_range π).trans (list_of_get p len)
  exact ⟨π,by unfold Reorders; rw [eq]; exact e,
    Interpolate.ofFn_inj (by rw [← list_of_range (G ∘ π),← List.map_map,eq,r])⟩

/-- No reordering is performed by any interior node. -/
def Stable : {jobs : List Job} → {F G : Shapes s} → Plan s jobs F G → Prop
  | _,_,_,.done .. => True
  | _,_,_,.fork _ tail => ∀ h, Stable (tail h)
  | _,_,_,.sort .. => False

namespace Play

/-- Both endpoints can be prescribed in advance, independently of the ranks. -/
theorem forkTo (h : Play jobs A B) (F G : Shapes s)
    (p : (List.ofFn F).Perm A) (q : (List.ofFn G).Perm B) :
    ∃ P : Plan s jobs F G, Stable P := by
  induction h generalizing F with
  | nil r =>
    obtain ⟨π,e,f⟩ := root_order ((p.trans r).trans q.symm)
    exact ⟨.done π e f,trivial⟩
  | step h _ ih =>
    obtain ⟨a,rfl,r⟩ := h F p
    have next := fun i => ih (a.next i) ((perm_next a i).trans r) q
    exact ⟨.fork a (fun i => Classical.choose (next i)),
      fun i => Classical.choose_spec (next i)⟩

theorem stable (h : Play jobs A B) (F : Shapes s) (p : (List.ofFn F).Perm A) :
    ∃ G : Shapes s, (List.ofFn G).Perm B ∧ ∃ P : Plan s jobs F G, Stable P := by
  have len : s = B.length := by simpa using p.length_eq.trans h.length
  let G := fun i : Fin s => B.get (Fin.cast len i)
  have q : (List.ofFn G).Perm B := by rw [show List.ofFn G = B from list_of_get B len]
  exact ⟨G,q,h.forkTo F G p q⟩

/-- Drop-in replacement for Play.plan. -/
theorem fork (h : Play jobs A B) (F : Shapes s) (p : (List.ofFn F).Perm A) :
    ∃ G : Shapes s, (List.ofFn G).Perm B ∧ Nonempty (Plan s jobs F G) := by
  obtain ⟨G,q,P,_⟩ := h.stable F p
  exact ⟨G,q,⟨P⟩⟩

end Play

open PackedHistory (Policy Active)

def parentAt (j : Job) :=
  face j.batch j.sw ⟨j.a+1,j.b+j.r,j.b+j.r+j.a,.z⟩

def childAt (j : Job) (u : Fin 4) :=
  face j.batch j.sw ⟨j.a+1,Interpolate.sourceLength j.a j.b j.c u,
    Interpolate.targetLength j.a j.b j.c u,if decide (u=3) then .y else .z⟩

def advance (j : Job) (F : Shapes s) (u x : List (Fin s)) : Shapes s :=
  fun i => if i ∈ u then childAt j (if i ∈ x then 3 else 0) else F i

theorem active_parent (a : Layout s j) (i : Fin s) (hi : i ∈ a.active.roots) :
    a.start i = parentAt j := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  simp only [Layout.start,Layout.axes,orient_shape,Function.comp_apply,
    Layout.position,Split.join,Split.at_pos]
  rfl

theorem active_child (a : Layout s j) (h : Rank j.batch) :
    advance j a.start a.active.roots (a.active.exchange h) = a.next h := by
  funext i
  by_cases hi : i ∈ a.active.roots
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    rw [advance,ite_eq_left hi]
    simp only [Layout.next,Layout.axes,orient_shape,Function.comp_apply,
      Layout.position,Split.join,Split.at_pos,Sum.elim_inl,Block.active,
      child,Active.labels,Layout.root_eq]
    rfl
  rw [advance,ite_eq_right hi]
  simp only [Layout.start,Layout.next,Layout.axes,orient_shape,Function.comp_apply,Split.join]
  cases e : a.split.read i with
  | inr k => rfl
  | inl k =>
    exact False.elim (hi (List.mem_map.mpr ⟨k,List.mem_finRange k,
      show a.split.pos (.inl k) = i from e ▸ a.split.at_read i⟩))

/-- Replay the *actual* exchange lists of the policy. No layout or
hidden root permutation is supplied to the replay. -/
def Replay (G : Shapes s) : (jobs : List Job) → Shapes s →
    Policy (Fin s) (jobs.map Job.batch) → PackedHistory.History (jobs.map Job.batch) → Prop
  | [],F,_,_ => (List.ofFn F).Perm (List.ofFn G)
  | j::l,F,(a,P),(h,w) =>
    (∀ i ∈ a.roots, F i = parentAt j) ∧
      Replay G l (advance j F a.roots (a.exchange h)) (P (a.exchange h)) w

theorem Stable.replay {P : Plan s jobs F G} (h : Stable P)
    (w : PackedHistory.History (jobs.map Job.batch)) : Replay G jobs F P.policy w := by
  induction P with
  | done π perm eq =>
    change (List.ofFn _).Perm (List.ofFn _)
    rw [eq,← list_of_range,← List.map_map,← list_of_range]
    exact perm.map _
  | sort => exact False.elim h
  | @fork j l G a tail ih =>
    obtain ⟨i,x⟩ := w
    exact ⟨active_parent a,by
      change Replay G l (advance j a.start a.active.roots (a.active.exchange i))
        ((Plan.fork a tail).policy.2 (a.active.exchange i)) x
      rw [active_child,Plan.policy_fork]
      exact ih i (h i) x⟩


open PackedHistory (Batch)
open RunClock (branch)

theorem layout_of_active (a : Active (Fin s) j.batch) (F : Shapes s)
    (fits : ∀ i ∈ a.roots, F i = parentAt j) :
    ∃ u : Layout s j, u.active = a ∧ F = u.start := by
  let keep := fun i => decide (i ∈ a.roots)
  let rest := (List.finRange s).filter (fun i => !keep i)
  have live : ((List.finRange s).filter keep).Perm a.roots := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
      (List.nodup_finRange _)) a.distinct).mpr
    intro i
    simp [keep]
  have roots : List.ofFn a.root = a.roots := list_of_get a.roots a.size.symm
  have perm : (List.ofFn (id : Fin s → Fin s)).Perm (List.ofFn a.root ++ rest) := by
    rw [roots,← list_of_range,List.map_id]
    exact (List.filter_append_perm keep _).symm.trans (live.append_right _)
  obtain ⟨π,e,_⟩ := perm_positions _ _ _ perm
  let H := localize j.batch j.sw ∘ F
  let u : Layout s j := ⟨_,π,π.last H⟩
  have pos : u.position = a.root := by
    have p := congrArg π.first e
    rw [Split.first_join] at p
    exact p
  have eq : u.active = a := by
    have h : u.active.roots = a.roots := by
      change (List.finRange _).map u.position = _
      rw [pos,list_of_range,roots]
    exact (show ∀ (A B : Active (Fin s) j.batch), A.roots = B.roots → A = B from by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl) _ _ h
  refine ⟨u,eq,?_⟩
  funext i
  by_cases hi : i ∈ a.roots
  · rw [fits _ hi,active_parent _ _ (by rw [eq]; exact hi)]
  simp only [Layout.start,Layout.axes,orient_shape,Function.comp_apply]
  change F i = face _ _ (π.join _ (π.last H) i)
  rw [Split.join]
  cases t : π.read i with
  | inl k =>
    apply False.elim
    apply hi
    rw [← roots,← list_of_range,← pos]
    exact List.mem_map.mpr ⟨k,List.mem_finRange k,
      show π.pos (.inl k) = i from t ▸ π.at_read i⟩
  | inr k =>
    change F i = face _ _ (H (π.pos (.inr k)))
    rw [show π.pos (.inr k) = i from t ▸ π.at_read i]
    exact (undo _ _ _).1.symm

/-- Invalid exchange lists are sent down rank zero. This is the
convention used by both Plan.policy and the dyadic clock. -/
noncomputable def normalize : {l : List Batch} → Policy (Fin s) l → Policy (Fin s) l
  | [],_ => ()
  | _::_,(a,P) => branch a (fun h => normalize (P (a.exchange h)))

theorem normalize_branch {l : List Batch} {b : Batch} (a : Active (Fin s) b)
    (P : Rank b → Policy (Fin s) l) :
    normalize (branch a P) = branch a (fun h => normalize (P h)) := by
  rw [normalize]
  apply congrArg (branch a)
  funext h
  exact congrArg normalize (RunClock.follow a P h)

private theorem normalize_fixed {l : List Batch} {b : Batch} (a : Active (Fin s) b)
    (P : Rank b → Policy (Fin s) l) (fixed : ∀ h, normalize (P h) = P h) :
    normalize (branch a P) = branch a P :=
  (normalize_branch a P).trans (congrArg (branch a) (funext fixed))

theorem normalize_clock (c : RunClock.Config) (ps : List ThinMatmul.Dyadic.Pair)
    {v : RunClock.Counts} (w : RunClock.State s v) :
    normalize (c.policy ps w) = c.policy ps w := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [RunClock.Config.policy,RunClock.Config.play]
    repeat' (apply normalize_fixed; intro)
    exact ih _

private theorem history (bs : List Batch) : Nonempty (PackedHistory.History bs) := by
  induction bs with
  | nil => exact ⟨()⟩
  | cons b bs ih =>
    obtain ⟨w⟩ := ih
    exact ⟨(⟨0,PackedHistory.bin_pos b.fit⟩,w)⟩

theorem of_replay (Q : Policy (Fin s) (jobs.map Job.batch))
    (ok : ∀ w, Replay G jobs F Q w) :
    ∃ P : Plan s jobs F G, Stable P ∧ P.policy = normalize Q := by
  induction jobs generalizing F with
  | nil =>
    obtain ⟨π,e,f⟩ := root_order (F:=F) (G:=G) (ok ())
    exact ⟨.done π e f,trivial,rfl⟩
  | cons j l ih =>
    obtain ⟨a,Q⟩ := Q
    obtain ⟨w⟩ := history ((j::l).map Job.batch)
    obtain ⟨u,rfl,rfl⟩ := layout_of_active (j:=j) a F (ok w).1
    have t (i : Rank j.batch) := ih (F:=u.next i) (Q (u.active.exchange i))
      (fun z => by rw [← active_child]; exact (ok (i,z)).2)
    let tail := fun i => Classical.choose (t i)
    refine ⟨.fork u tail,fun i => (Classical.choose_spec (t i)).1,?_⟩
    change branch u.active (fun i => (tail i).policy) =
      branch u.active (fun i => normalize (Q (u.active.exchange i)))
    exact congrArg (branch u.active) (funext fun i => (Classical.choose_spec (t i)).2)

/-- When the rootwise transitions follow the clock, the realized
policy agrees even on malformed exchange lists. -/
theorem of_clock (c : RunClock.Config) (ps : List ThinMatmul.Dyadic.Pair)
    {v : RunClock.Counts} (w : RunClock.State s v)
    (eq : c.batches ps v = jobs.map Job.batch)
    (ok : ∀ h, Replay G jobs F (eq ▸ c.policy ps w) h) :
    ∃ P : Plan s jobs F G, Stable P ∧ P.policy = (eq ▸ c.policy ps w) := by
  have fixed {l l' : List Batch} (e : l = l') (Q : Policy (Fin s) l)
      (h : normalize Q = Q) : normalize (e ▸ Q : Policy (Fin s) l') = (e ▸ Q) := by
    subst l'
    exact h
  obtain ⟨P,h,t⟩ := of_replay _ ok
  exact ⟨P,h,t.trans (fixed eq _ (normalize_clock c ps w))⟩

end ThinMatmul.ClockPlan
