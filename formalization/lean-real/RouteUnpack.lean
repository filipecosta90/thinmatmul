import RouteFlow
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical


def unpackX : (l : Nat) → {T : Fin l → Tensor K} → (product K l T).X → (∀ i, (T i).X)
  | 0,_,_ => fun i => Fin.elim0 i
  | l+1,T,x => Fin.cases x.1 (unpackX l (T:=fun i => T i.succ) x.2)

@[simp] theorem unpack_packX {T : Fin l → Tensor K} (x : ∀ i, (T i).X) :
    unpackX l (T:=T) (packX l (T:=T) x) = x := by
  induction l with
  | zero => exact funext fun i => Fin.elim0 i
  | succ l ih =>
    exact funext (Fin.cases rfl (fun i => congrFun
      (ih (T:=fun i => T i.succ) (fun i => x i.succ)) i))

@[simp] theorem pack_unpackX {T : Fin l → Tensor K} (x : (product K l T).X) :
    packX l (T:=T) (unpackX l (T:=T) x) = x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    exact Prod.ext rfl (ih (T:=fun i => T i.succ) x.2)

def packedX {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool)
    (x : (outcome D q).X) (y : (product K l T).X) :=
  let a := unpackX l (T:=fun i => D i (q i)) x
  let b := unpackX l (T:=T) y
  (List.ofFn (fun i => ((f i).step (q i)).maps.left (a i) (b i))).prod

theorem batch_eq_left {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool) :
    (batch l f q).maps.left = packedX f q := by
  funext x y
  change (product K l (fun i => D i (q i))).X at x
  have h := batch_left f q (unpackX l (T:=fun i => D i (q i)) x) (unpackX l (T:=T) y)
  rw [pack_unpackX,pack_unpackX] at h
  exact h


def unpackY : (l : Nat) → {T : Fin l → Tensor K} → (product K l T).Y → (∀ i, (T i).Y)
  | 0,_,_ => fun i => Fin.elim0 i
  | l+1,T,x => Fin.cases x.1 (unpackY l (T:=fun i => T i.succ) x.2)

@[simp] theorem unpack_packY {T : Fin l → Tensor K} (x : ∀ i, (T i).Y) :
    unpackY l (T:=T) (packY l (T:=T) x) = x := by
  induction l with
  | zero => exact funext fun i => Fin.elim0 i
  | succ l ih =>
    exact funext (Fin.cases rfl (fun i => congrFun
      (ih (T:=fun i => T i.succ) (fun i => x i.succ)) i))

@[simp] theorem pack_unpackY {T : Fin l → Tensor K} (x : (product K l T).Y) :
    packY l (T:=T) (unpackY l (T:=T) x) = x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    exact Prod.ext rfl (ih (T:=fun i => T i.succ) x.2)

def packedY {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool)
    (x : (outcome D q).Y) (y : (product K l T).Y) :=
  let a := unpackY l (T:=fun i => D i (q i)) x
  let b := unpackY l (T:=T) y
  (List.ofFn (fun i => ((f i).step (q i)).maps.right (a i) (b i))).prod

theorem batch_eq_right {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool) :
    (batch l f q).maps.right = packedY f q := by
  funext x y
  change (product K l (fun i => D i (q i))).Y at x
  have h := batch_right f q (unpackY l (T:=fun i => D i (q i)) x) (unpackY l (T:=T) y)
  rw [pack_unpackY,pack_unpackY] at h
  exact h


def unpackZ : (l : Nat) → {T : Fin l → Tensor K} → (product K l T).Z → (∀ i, (T i).Z)
  | 0,_,_ => fun i => Fin.elim0 i
  | l+1,T,x => Fin.cases x.1 (unpackZ l (T:=fun i => T i.succ) x.2)

@[simp] theorem unpack_packZ {T : Fin l → Tensor K} (x : ∀ i, (T i).Z) :
    unpackZ l (T:=T) (packZ l (T:=T) x) = x := by
  induction l with
  | zero => exact funext fun i => Fin.elim0 i
  | succ l ih =>
    exact funext (Fin.cases rfl (fun i => congrFun
      (ih (T:=fun i => T i.succ) (fun i => x i.succ)) i))

@[simp] theorem pack_unpackZ {T : Fin l → Tensor K} (x : (product K l T).Z) :
    packZ l (T:=T) (unpackZ l (T:=T) x) = x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    exact Prod.ext rfl (ih (T:=fun i => T i.succ) x.2)

def packedZ {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool)
    (x : (outcome D q).Z) (y : (product K l T).Z) :=
  let a := unpackZ l (T:=fun i => D i (q i)) x
  let b := unpackZ l (T:=T) y
  (List.ofFn (fun i => ((f i).step (q i)).maps.out (a i) (b i))).prod

theorem batch_eq_out {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool) :
    (batch l f q).maps.out = packedZ f q := by
  funext x y
  change (product K l (fun i => D i (q i))).Z at x
  have h := batch_out f q (unpackZ l (T:=fun i => D i (q i)) x) (unpackZ l (T:=T) y)
  rw [pack_unpackZ,pack_unpackZ] at h
  exact h

end
end ThinMatmul.PackedBranch.Parallel
