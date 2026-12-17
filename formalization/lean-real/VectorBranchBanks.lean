import VectorBranchBuffer

/-!
# Reusing one temporary bank across reserved copies

The padded first digit allows one extra bank. Reuse it for each
active digit value in turn. At the end of a pass, every copy has
received the next sparse layer and is back at its own address.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Buffer
open IntegralLayers (raw cleared exponent Factor)
open WindowPower (budget)
open Layer (applyStep)
open ChainRows (locate locate_some)
open Stack (Plain)
noncomputable section
open Classical
variable {n d C P B m h : ℕ} {hm : 0 < m} {X S : Type}

theorem capacity (u : Schedule X) (s : Schedule S) (sd : s.entries.Nodup)
    (dst : Fin h × X ↪ S) (room : (h+1)*u.size ≤ s.size) :
    ∃ tmp : X ↪ S, ∀ i x y, dst (i,x) ≠ tmp y := by
  let := Fintype.ofList u.entries u.covers
  let := Fintype.ofList s.entries s.covers
  let hit := Set.range dst
  have sz : Fintype.card hit = h * Fintype.card X :=
    (Fintype.card_congr (Equiv.ofInjective dst dst.injective)).symm.trans
      (by rw [Fintype.card_prod,Fintype.card_fin])
  have a : Fintype.card S = s.size := List.toFinset_card_of_nodup sd
  have b : Fintype.card X ≤ u.size := List.toFinset_card_le u.entries
  have avail : Fintype.card X ≤ Fintype.card (hitᶜ : Set S) := by
    rw [Fintype.card_compl_set,sz,a]
    have c := (Nat.mul_le_mul_left (h+1) b).trans room
    rw [Nat.succ_mul] at c
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le avail
  exact ⟨⟨fun x => (j x).val,fun _ _ e => j.injective (Subtype.ext e)⟩,
    fun i x y e => (j y).property ⟨(i,x),e⟩⟩

variable {u : Schedule X} {s : Schedule S} (hn : 0 < n) (hd : 0 < d)
  (nd : u.entries.Nodup) (sd : s.entries.Nodup)
  (dst : Fin h × X ↪ S) (tmp : X ↪ S) (sep : ∀ i x y, dst (i,x) ≠ tmp y)

def bank (sep : ∀ i x y, dst (i,x) ≠ tmp y) (i : Fin h) : X × Bool ↪ S :=
  ⟨fun t => if t.2 then tmp t.1 else dst (i,t.1),by
    rintro ⟨x,_|_⟩ ⟨y,_|_⟩ e
    · exact Prod.ext (congrArg Prod.snd (dst.injective e)) rfl
    · exact (sep i x y e).elim
    · exact (sep i y x e.symm).elim
    · exact Prod.ext (tmp.injective e) rfl⟩

theorem off {i j : Fin h} (ne : i ≠ j) (x : X) :
    locate (bank dst tmp sep i) (dst (j,x)) = none := by
  cases e : locate (bank dst tmp sep i) (dst (j,x)) with
  | none => rfl
  | some z =>
    obtain ⟨y,b⟩ := z
    have a := locate_some _ _ _ e
    cases b
    · exact (ne (congrArg Prod.fst (dst.injective a))).elim
    · exact (sep j x y a.symm).elim

include hn hd nd sd sep in
theorem every (g : Plain hm P X) (bits : EdgeBits m B (plainFactor g).cleared)
    (l : List (Fin h)) (unique : l.Nodup) :
    ∃ f : Graded hm n d C (P+1) s, Eff B (l.length*2) f ∧
      ∀ v i x, Layer.run (raw f.fs) v (dst (i,x)) =
        if i ∈ l then applyStep (plainFactor g).raw (fun y => v (dst (i,y))) x else v (dst (i,x)) := by
  induction l with
  | nil => exact ⟨empty hm n d C _ s,empty_eff,by simp [empty,raw,Layer.run]⟩
  | cons j l ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp unique
    obtain ⟨f,ef,run⟩ := ih nd'
    refine ⟨f.append (both C nd sd hn hd (bank dst tmp sep j) g),?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      exact ef.append (both_eff hn hd nd sd _ g bits)
    · intro v i x
      rw [run_append]
      by_cases e : j = i
      · subst i
        rw [ite_eq_left List.mem_cons_self]
        refine (both_run hn hd nd sd _ _ _ x).trans ?_
        have step (y) : Layer.run (raw f.fs) v (dst (j,y)) = v (dst (j,y)) :=
          (run v j y).trans (ite_eq_right ne)
        exact congrArg (fun w => applyStep (plainFactor g).raw w x) (funext step)
      · rw [both_idle hn hd nd sd _ _ _ _ (off dst tmp sep e x),run]
        simp [Ne.symm e]

include hn hd nd sd in
theorem program (room : (h+1)*u.size ≤ s.size) (gs : StepList hm X P)
    (scale : exponent gs = 0) (bits : ∀ f ∈ cleared gs, EdgeBits m B f) :
    ∃ f : Graded hm n d C (P+1) s, Eff B (gs.length*(h*2)) f ∧
      ∀ v i x, Layer.run (raw f.fs) v (dst (i,x)) =
        Layer.run (raw gs) (fun y => v (dst (i,y))) x := by
  induction gs with
  | nil =>
    exact ⟨empty hm n d C _ s,by simpa using (empty_eff (B:=B) (hm:=hm)
      (n:=n) (d:=d) (C:=C) (P:=P+1) (s:=s)),fun _ _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨tmp,sep⟩ := capacity u s sd dst room
    obtain ⟨k,g⟩ := g
    change k + exponent gs = 0 at scale
    obtain ⟨rfl,e⟩ := Nat.add_eq_zero_iff.mp scale
    obtain ⟨f,eff,run⟩ := every (C:=C) hn hd nd sd dst tmp sep g
      (bits _ List.mem_cons_self) _ (List.nodup_finRange h)
    obtain ⟨q,eq,act⟩ := ih e (fun f hf => bits _ (List.mem_cons_of_mem _ hf))
    refine ⟨f.append q,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (h*2)]
      rw [List.length_finRange] at eff
      exact eff.append eq
    · intro v i x
      rw [run_append,act]
      have e : (fun y => Layer.run (raw f.fs) v (dst (i,y))) =
          applyStep (plainFactor g).raw (fun y => v (dst (i,y))) := by
        funext y
        exact (run v i y).trans (ite_eq_left (List.mem_finRange _))
      rw [e]
      rfl

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Buffer
