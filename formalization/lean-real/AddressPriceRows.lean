import AddressPriceAttempt
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveCap.Inventory.Address
open PackedBranch (Job Layout Dots Shapes Plan Pooled Pools returned)
open PackedBranch.Parallel (Method Flow Relabel Frame)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank)
open BlockVariance (Move)
open ReaderSwap (Digit)
open Cascade.Compile (Poly)
variable {m s n k d N p b c : ℕ} {hm : 0 < m} {j : Job} {a : RunClock.Config}
  {u : Method (K hm) j} {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


set_option exponentiation.threshold 50000

/-- An entire address row is computed by a single program over its
source interval, or simply by copying that interval. -/
def Programmed (p : ℕ) (w : List ℕ) :=
  (∃ k, w = List.ofFn (fun i : Fin k => i.val)) ∨
  ∃ k l, ∃ (f : Fin k ≃ Fin l), Built f p ∧ w = List.ofFn (fun i => (f i).val)

theorem Tagged.atAxis {r : Relabel V W} (t : Tagged r p) (i : Fin 3) :
    Programmed p (sendList r i) := by
  rcases t i with h|⟨f,b,h⟩
  · exact .inl ⟨W i,congrArg List.ofFn (funext h)⟩
  · exact .inr ⟨_,_,f,b,congrArg List.ofFn (funext fun x => congrArg Fin.val (h x))⟩

theorem Tree.axis {f : Flow (K hm) s W q V} (t : Tree p f) (i : Fin 3) :
    ∀ w ∈ addresses hm i f, Programmed p w := by
  induction f with
  | done r =>
    rw [Tree] at t
    simpa only [addresses,List.mem_singleton,forall_eq] using t.atAxis i
  | sort => simp [addresses]
  | fork x g ih =>
    rw [Tree] at t
    intro w hw
    rw [addresses] at hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact t.1.atAxis i
    obtain ⟨h,_,hit⟩ := List.mem_flatMap.mp mem
    exact ih h (t.2 h) w hit

def ProgrammedFile (p : ℕ) (f : File) := ∀ l ∈ f, ∀ w ∈ l, Programmed p w

theorem Tree.quoted {f : Flow (K hm) s W q V} (t : Tree p f) :
    ProgrammedFile p (book f) := by
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact t.axis i

/-- Charge once for creating the layout, then once per actual send,
also charging for the list entries. Empty pages and rows are included. -/
def traffic (p : ℕ) (t : File) :=
  (t.map (fun page => 1 + (page.length + page.flatten.length)*(p+1))).sum

def price (N : ℕ) := 3 * (1 + (N^2068 + N^21012)*(limit N+1))

theorem charge {t : File} (h : Bounded N t) : traffic (limit N) t ≤ price N := by
  let b := 1 + (N^2068 + N^21012)*(limit N+1)
  refine (List.sum_le_length_nsmul _ b (fun k hk => ?_)).trans ?_
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add (h.rows l hl).count (h.words l hl))) _
  rw [List.length_map,h.axes,smul_eq_mul]
  exact le_rfl

theorem limit_poly : Poly limit := by
  have n := Poly.linear
  have c := Poly.constant
  have a := (c 2).mul n
  have q := (n.power 2).add (c 1)
  have t := ((q.mul q).mul ((n.power 94).add (c 1))).add (c 1)
  have e := (c 64).mul (t.power 4)
  have r : Poly rows := (a.add (c 1)).mul (e.add (c 8))
  have d : Poly reserve := ((((n.power 20).add (c 1)).mul (r.add (c 6))).add
    ((a.add (c 1)).mul (r.add (c 8)))).add (c 6)
  have v : Poly quantum := ((((c 4).mul d).add ((c 10).mul r)).add
    ((c 10).mul ((c 32).mul (a.add (c 1))))).add (c 200)
  exact ((c 2).mul (v.add (((n.power 20).add a).mul v))).add v

theorem price_poly : Poly price := by
  have n := Poly.linear
  have c := Poly.constant
  exact (c 3).mul ((c 1).add (((n.power 2068).add (n.power 21012)).mul
    (limit_poly.add (c 1))))

variable {x : Pools}

def billed (N : ℕ) (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (ok : Pooled jobs (n^50) V x) : Option (File × ℕ) :=
  (generate hm hn z q (Nat.pow_pos (by omega)) ok).map fun t => (t,traffic (limit N) t)

/-- No oracle for the register placement is supplied. Each program
certificate is derived from the exact signed-off selector hit. -/
theorem ticket (hm : 0 < m) (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      Inventory.select hm u.hn z q (Nat.pow_pos (by have := u.hn; omega)) ok =
        some ⟨u.kept,u.fits,f⟩ ∧
      Tree (limit N) f ∧ ProgrammedFile (limit N) (book f) ∧
      billed N hm u.hn z q ok = some (book f,traffic (limit N) (book f)) ∧
      traffic (limit N) (book f) ≤ price N ∧
      (Inventory.ticket hm u.hn z q ok).run.1 = (0,[],[],book f) := by
  obtain ⟨_,f,hf,_,bounded,_,run⟩ := ticket_exact hm u mark ok room
  have proof : Tree (limit N) f := selected u mark room _ ok _ hf
  refine ⟨f,hf,proof,proof.quoted,?_,charge bounded,run⟩
  unfold billed
  rw [generate_eq,hf]
  rfl

end ThinMatmul.LiveCap.Inventory.Address
