import GuardedPageSearch

/-! The finite input depends only on the area and the machine. Its
integer-only runner agrees on every candidate, including the failures. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n n₁ n₂ N C L a b : ℕ}

abbrev Stack (n n₁ n₂ N C L : ℕ) :=
  Shelf n N C L × Shelf n₁ N C L × Shelf n₂ N C L

def cut (N : ℕ) (p : Triple n n₁ n₂ C L) : Stack n n₁ n₂ N C L :=
  ⟨store N p.1, store N p.2.1, store N p.2.2⟩

def pagedTriple (p : Stack n n₁ n₂ N C L) : Runtime 3 :=
  usePages p.1 (usePages p.2.1 (usePages p.2.2 empty))

theorem triple_eq (M : Menu n n₁ n₂ C L) (p : Triple n n₁ n₂ C L) (a b : ℕ)
    (xs : List Entry) (hit : xs ∈ trials [n,n₁,n₂] N) :
    pagedTriple (cut N p) a b xs = trialList M p a b xs := by
  obtain ⟨q,u,v,h,w,ys,rfl,s,_,_,_,_,hy,by'⟩ :=
    unroll hit (N:=8*N) (by simp)
  obtain ⟨q',u',v',h',w',zs,rfl,s',_,_,_,_,hz,bz⟩ := unroll hy by'
  obtain ⟨q'',u'',v'',h'',w'',ls,rfl,s'',_⟩ := unroll hz bz
  unfold trialList runThree pagedTriple cut
  apply usePages_eq _ _ _ _ _ _ _ _ _ s
  apply usePages_eq _ _ _ _ _ _ _ _ _ s'
  exact usePages_eq _ _ _ _ _ _ _ _ _ s'' rfl

theorem on_list (f g : Runtime 3) (a b K W R : ℕ) (xs : List (List Entry))
    (h : ∀ l ∈ xs, f a b l = g a b l) :
    search f a b K W R xs = search g a b K W R xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [search,search,h _ List.mem_cons_self,ih (fun l hl => h l (List.mem_cons_of_mem _ hl))]

theorem scan_pages (M : Menu n n₁ n₂ C L) (ps : List (Triple n n₁ n₂ C L)) (N a b K W R : ℕ) :
    scan (trials [n,n₁,n₂] N) a b K W R ((ps.map (cut N)).map pagedTriple) =
      scan (trials [n,n₁,n₂] N) a b K W R (ps.map (trialList M)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,scan,scan,ih,
      on_list _ _ _ _ _ _ _ _ (triple_eq M p a b)]

def retained (M : Machine) (N : ℕ) :=
  M.table.stations.map (cut N)

def fromPages (a b K W R : ℕ) (ps : List (Stack n n₁ n₂ (a*b) C L)) :=
  scan (trials [n,n₁,n₂] (a*b)) a b K W R (ps.map pagedTriple)

def paged (M : Machine) (a b K W R : ℕ) :=
  fromPages a b K W R (retained M (a*b))

theorem paged_eq (M : Machine) (a b K W R : ℕ) :
    paged M a b K W R = execute M a b K W R := by
  unfold paged fromPages retained execute
  rw [scan_pages M.table, Meter.stations]

def pagesIn (p : Stack n n₁ n₂ N C L) :=
  p.1.val.table.entries.length + p.2.1.val.table.entries.length + p.2.2.val.table.entries.length

theorem stack_bound (p : Stack n n₁ n₂ N C L) : pagesIn p ≤ 3*((8*N).log2+1) := by
  rw [pagesIn,p.1.val.table.len,p.2.1.val.table.len,p.2.2.val.table.len]
  have := Flat.few_pages n N
  have := Flat.few_pages n₁ N
  have := Flat.few_pages n₂ N
  omega

theorem retained_bound (M : Machine) (N : ℕ) :
    ((retained M N).map pagesIn).sum ≤
      (M.n+1)*((M.mid+1)*(M.bot+1))*(3*((8*N).log2+1)) := by
  have count := M.count
  rw [← Meter.stations,List.length_map] at count
  apply (sum_bounded (retained M N) _ (fun p _ => stack_bound p)).trans
  rw [retained,List.length_map]
  exact Nat.mul_le_mul_right _ count

end ThinMatmul.Cascade.Compile.Guarded
