import RouteStamp
import LiveMapped
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout dotU dotW config)
open PackedBranch.Parallel.Test (Raw)
open IntegralAlgebra (K)
open PackedHistory (Rank)
open PackedBranch.Parallel
open scoped Classical
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {j : Job}
  {V : Dots} {P : Type} {I b : ℕ}
  (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
  (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held)) (h : Rank j.batch)

open ReaderResidue (label)
open ReaderSwap (a1)
variable {τ : Stamp} {σ : RunClock.Config}

theorem methodY (side : j.batch.held = if j.sw then 1 else 2)
    (r : Match σ τ u) (exact : ExactMethod u) :
    ∃ (n : ℕ) (hn : 0 < n) (hr : 0 < j.r) (c : ReaderSwap.p false n = j.p+1)
      (size : j.b = n*j.r), u = Method.first _ hn hr c size := by
  have hs : u.second = false := by
    rw [r.second]
    have e := r.stamp.held
    have t := r.stamp.turn
    rw [e,t] at side
    cases hc : σ.chooseZ τ.1 <;> cases hd : τ.2.1 <;> cases he : τ.2.2 <;>
      simp [hc,hd,he] at side ⊢
  rcases exact with f|g|z
  · exact f
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := g; contradiction
  cases sw : j.sw <;> simp [sw,z.1] at side

theorem liveY (side : j.batch.held = if j.sw then 1 else 2)
    (r : Match σ τ u) (exact : ExactMethod u) {W : ℕ} {q : Bool}
    (y : NextY u W q) (x : PrevY u W) (hd : 0 < d) (div : d ∣ j.r)
    (nonzero : kernelY u W q y x ≠ 0) :
    (branchLabel d q).run (label hd x.1.val) = label hd y.1.val := by
  obtain ⟨n,hn,hr,count,size,rfl⟩ := methodY u side r exact
  have sz : j.c+j.a = a1 false n*j.r := by
    have e := j.size
    rw [← count,ReaderSwap.p,Nat.add_mul,size] at e
    
    omega
  obtain ⟨batch,sw,p,a,b,c,h,dim⟩ := j
  dsimp only at size
  subst b
  exact (first_reader (K:=K hm) hn hr sz hd div q y x.1 x.2 nonzero).2

def CongruentY (x : InY a) (y : OutY a h) : Prop :=
  ∀ i d (hd : 0 < d), d ∣ j.r →
    (branchLabel d (Split.bits a.active h i)).run (label hd (x i).val) = label hd (y i).val

theorem sumY (side : j.batch.held = if j.sw then 1 else 2)
    (r : Match σ τ u) (exact : ExactMethod u)
    (old : Input P u w) (new : Output P a u w h) (x : InY a) (y : OutY a h)
    (nonzero : (List.ofFn (localY a u w h old new x y)).prod ≠ 0) :
    CongruentY a h x y := by
  intro i d hd div
  have nz (i : Fin j.batch.s) : localY a u w h old new x y i ≠ 0 :=
    fun zero => nonzero (zero_term _ i zero)
  exact liveY u side r exact (W:=active a w i) (q:=Split.bits a.active h i)
    (y i,new.1.2.2 i,(divide a u w h new.2).1 i)
    (x i,(prepare P a u w old).2 i) hd div (nz i)


theorem methodZ (side : j.batch.held = if j.sw then 2 else 1)
    (r : Match σ τ u) (exact : ExactMethod u) :
    ∃ (n : ℕ) (hn : 0 < n) (hr : 0 < j.r) (c : ReaderSwap.p true n = j.p+1)
      (size : j.c = n*j.r), u = Method.last _ hn hr c size := by
  have hs : u.second = true := by
    rw [r.second]
    have e := r.stamp.held
    have t := r.stamp.turn
    rw [e,t] at side
    cases hc : σ.chooseZ τ.1 <;> cases hd : τ.2.1 <;> cases he : τ.2.2 <;>
      simp [hc,hd,he] at side ⊢
  rcases exact with f|g|z
  · obtain ⟨_,_,_,_,_,rfl⟩ := f; contradiction
  · exact g.2
  cases sw : j.sw <;> simp [sw,z.1] at side

theorem liveZ (side : j.batch.held = if j.sw then 2 else 1)
    (r : Match σ τ u) (exact : ExactMethod u) {W : ℕ} {q : Bool}
    (y : NextZ u W q) (x : PrevZ u W) (hd : 0 < d) (div : d ∣ j.r)
    (nonzero : kernelZ u W q y x ≠ 0) :
    (branchLabel d q).run (label hd x.1.val) = label hd y.1.val := by
  obtain ⟨n,hn,hr,count,size,rfl⟩ := methodZ u side r exact
  have sz : j.b+j.a = n*j.r := by
    have e := j.size
    rw [← count,ReaderSwap.p,Nat.add_mul,size] at e
    change n*j.r + n*j.r = _ at e
    omega
  obtain ⟨batch,sw,p,a,b,c,h,dim⟩ := j
  dsimp only at size
  subst c
  exact (second_reader (K:=K hm) hn hr sz hd div q y x.1 x.2 nonzero).2

def CongruentZ (x : InZ a) (y : OutZ a h) : Prop :=
  ∀ i d (hd : 0 < d), d ∣ j.r →
    (branchLabel d (Split.bits a.active h i)).run (label hd (x i).val) = label hd (y i).val

theorem sumZ (side : j.batch.held = if j.sw then 2 else 1)
    (r : Match σ τ u) (exact : ExactMethod u)
    (old : Input P u w) (new : Output P a u w h) (x : InZ a) (y : OutZ a h)
    (nonzero : (List.ofFn (localZ a u w h old new x y)).prod ≠ 0) :
    CongruentZ a h x y := by
  intro i d hd div
  have nz (i : Fin j.batch.s) : localZ a u w h old new x y i ≠ 0 :=
    fun zero => nonzero (zero_term _ i zero)
  exact liveZ u side r exact (W:=active a w i) (q:=Split.bits a.active h i)
    (y i,new.1.2.2 i,(divide a u w h new.2).1 i)
    (x i,(prepare P a u w old).2 i) hd div (nz i)

end
end ThinMatmul.LiveCap.Inventory
