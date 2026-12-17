import WindowBits

/-! Encode both cleared reader tables for every root of every
fork in the exact order in which the flow enumerates them. -/
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover.Bits
open GradedExpansion.Plan (sumOn)
variable {m P B s : ℕ}

def coeff (m B : ℕ) : Codec (E m) where
  send x := (signed B).many.send (List.ofFn fun i => (tower m).D.coord i x)
  get w :=
    let zs := (signed B).many.get w
    (sumOn (List.finRange _) fun i =>
      (tower m).D.base i * (tower m).D.embed (zs.1[i.val]?.getD 0),zs.2)

def page (m B : ℕ) : Codec (Page m) where
  send p := (unary.pair (coeff m B).many.many).send (p.src,p.rows)
  get w :=
    let t := (unary.pair (coeff m B).many.many).get w
    (⟨t.1.1,t.1.2⟩,t.2)

def entry (m B : ℕ) : Codec (Entry m) := ((page m B).pair (page m B)).many
def file (m B : ℕ) := (entry m B).many

def cost (k x : ℕ) := k*(x+1)+1
def cellBits (m B : ℕ) := cost (Fourier.rank (SmoothOrders.orders m)) (B+2)
def pageBits (m B P : ℕ) := P+1+cost P (cost P (cellBits m B))
def entryBits (m B P s : ℕ) := cost s (pageBits m B P + pageBits m B P)

theorem grow {a b x y : ℕ} (h : a ≤ b) (g : x ≤ y) : cost a x ≤ cost b y :=
  Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right g _)) _

theorem coeff_ok (x : E m) (h : Height (SmoothOrders.orders m) x (2^B)) :
    (coeff m B).Exact x ∧ ((coeff m B).send x).length ≤ cellBits m B := by
  let z := List.ofFn fun i => (tower m).D.coord i x
  have hz : (signed B).many.Exact z := (signed B).exactMany (by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact signed_ok (h i))
  constructor
  · intro w
    change (_,_) = (x,w)
    simp only [coeff,show List.ofFn (fun i => (tower m).D.coord i x) = z from rfl,hz _]
    have sel (i : Fin (Fourier.rank (SmoothOrders.orders m))) :
        z[i.val]?.getD 0 = (tower m).D.coord i x := by simp [z,i.isLt]
    simp only [sel]
    exact congrArg (fun v => (v,w)) ((tower m).D.expand x)
  · have e := ((signed B).size z (B+2) (fun y _ => (signed_size y B).le)).2
    unfold z at e
    rw [List.length_ofFn] at e
    exact e

theorem page_ok {p : Page m} (h : Page.Bounds P B p) :
    (page m B).Exact p ∧ ((page m B).send p).length ≤ pageBits m B P := by
  have rows : (coeff m B).many.many.Exact p.rows :=
    (coeff m B).many.exactMany (fun r hr => (coeff m B).exactMany
      (fun x hx => (coeff_ok x ((h.2.2 r hr).2 _ hx)).1))
  constructor
  · intro w
    simp only [page,((unary_ok p.src).pair rows) _]
  · have e := ((coeff m B).many.size p.rows (cost P (cellBits m B)) (by
      intro r hr
      obtain ⟨hr',he⟩ := h.2.2 r hr
      refine ((coeff m B).size r (cellBits m B)
        (fun x hx => (coeff_ok x (he _ hx)).2)).2.trans ?_
      exact grow (hr'.le.trans (h.1.trans h.2.1)) le_rfl)).2
    simp only [page,Codec.pair,unary,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil]
    exact Nat.add_le_add (Nat.add_le_add_right (h.1.trans h.2.1) _) (e.trans (grow h.2.1 le_rfl))

variable {hm : 0 < m} {n : ℕ}
theorem recipe_ok (r : Recipe hm) (h : r.Fits s n P) :
    (entry m (n^29)).Exact r.emit ∧ ((entry m (n^29)).send r.emit).length ≤ entryBits m (n^29) P s := by
  constructor
  · apply Codec.exactMany
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have e := tables_ok _ _ (h.2 i)
    exact (page_ok e.1).1.pair (page_ok e.2.1).1
  · apply (Codec.size _ r.emit (pageBits m (n^29) P + pageBits m (n^29) P) ?_).2.trans
    · apply grow _ le_rfl
      exact (List.length_ofFn).le.trans h.1
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have e := tables_ok _ _ (h.2 i)
    rw [Codec.pair,List.length_append]
    exact Nat.add_le_add (page_ok e.1).2 (page_ok e.2.1).2

end ThinMatmul.IntegralAlgebra.Recover.Bits
