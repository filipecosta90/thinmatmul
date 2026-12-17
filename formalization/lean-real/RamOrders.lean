import RamMeasured
import CatalogFixed
/-! The two possible layouts can consume the same instructions. For a
single execution one may supply those instructions as explicit input,
or use a routine that returns different fitting plans for each query. -/
namespace ThinMatmul.WordRAM
open PackedRam (lanes lanes_pos blocks)
variable {a b c m d e f g h t D : ℕ} {q : Request}

def Design.pack (s : Design a b c) : Plans := fun x y z _ =>
  if p : a=x ∧ b=y ∧ c=z then
    some (cast (show Design a b c = Design x y z by rw [p.1,p.2.1,p.2.2]) s)
  else none

theorem Design.pack_exact (s : Design a b c) (n : ℕ) :
    s.pack a b c n = some s := by simp [pack]

theorem Design.meets {s : Design q.a q.b q.c} (ok : s.Fits q.limit) :
    s.pack.backend.Meets q :=
  Plans.meets (Plans.served (s.pack_exact _) ok)

def Quoted (q : Request) :=
  ∃ u : Offer q.a q.b q.c, u.middle.Fits q.limit ∧ u.last.Fits q.limit

theorem Quoted.ready (quote : Quoted q) :
    ∃ u : Offer q.a q.b q.c, u.middle.pack.backend.Meets q ∧
      u.last.pack.backend.Meets q.transposed := by
  obtain ⟨u,x,y⟩ := quote
  exact ⟨u,Design.meets x,Design.meets (q:=q.transposed) (s:=u.last) y⟩

def Supplier.middle (s : Supplier) : Plans :=
  fun a b c _ => (s.offer a b c).map Offer.middle

def Supplier.last (s : Supplier) : Plans :=
  fun a c b _ => (s.offer a b c).map Offer.last

def Supplier.Served (s : Supplier) (q : Request) :=
  ∃ u : Offer q.a q.b q.c, s.offer q.a q.b q.c = some u ∧
    u.middle.Fits q.limit ∧ u.last.Fits q.limit

theorem Supplier.Served.quoted {s : Supplier} (h : s.Served q) : Quoted q := by
  obtain ⟨u,_,b,c⟩ := h
  exact ⟨u,b,c⟩

theorem Supplier.Served.active {s : Supplier} (h : s.Served q) :
    s.middle.backend.Meets q ∧ s.last.backend.Meets q.transposed := by
  obtain ⟨u,hit,b,c⟩ := h
  exact ⟨Plans.meets (Plans.served (s:=u.middle) (by simp [middle,hit]) b),
    Plans.meets (Plans.served (q:=q.transposed) (s:=u.last) (by simp [last,Request.transposed,hit]) c)⟩

noncomputable section
open Filter Real Cascade
variable {A B δ ε Y ρ y γ : ℝ}

theorem root_for {P : ∀ a b c, Offer a b c → Prop} (H : ThinShape δ ρ ε y d e f h t)
    (supply : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ r x : ℝ,
      δ/4 ≤ r → r ≤ 1-δ/4 → 0 ≤ x → Y ≤ x →
      2*(1-r)*x = lg a → 2*r*x = lg c → lg b ≤ (κ r-ε/4)*x →
      ∃ u : Offer a b c, P a b c u ∧ u.Good m)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (fit : g ≤ h) (large : 2*Y ≤ lg (root d t)) :
    let Q := request d e f g t (1+2*m)
    ∃ u : Offer Q.a Q.b Q.c, P Q.a Q.b Q.c u ∧ u.middle.Fits Q.limit ∧ u.last.Fits Q.limit := by
  dsimp only
  obtain ⟨a,ra,ha,al,au⟩ := rounded_shape H.power hd
  obtain ⟨b,rb,hb,_,bu⟩ := rounded_shape H.power he
  obtain ⟨c,rc,hc,cl,cu⟩ := grouped_shape H.power hf hg fit
  obtain ⟨x,r,lo,hi,xp,_,eqA,eqC,room⟩ := factor_ratio (u:=lg a) (v:=lg c) (w:=lg b)
    H.pos H.lo H.hi H.gap H.small H.scale H.large (H.row.trans al)
    (by linarith only [H.row',au]) (by linarith only [H.col,H.lanes,cl])
    (by linarith only [H.col',cu]) (by linarith only [H.inner,bu]) (lg_nonneg hb)
  rw [(root_at H.power ra).1] at large
  have high : Y ≤ x := by linarith only [large,eqA,eqC,lg_nonneg hc]
  obtain ⟨u,p,good⟩ := supply _ _ _ ha hb hc r x lo hi xp high eqA eqC room
  rw [request,(root_at H.power ra).1,(root_at H.power rb).1,(root_at H.power rc).1]
  exact ⟨u,p,u.budgets good le_rfl⟩

theorem quote_root (H : ThinShape δ ρ ε y d e f h t)
    (supply : Covers (δ/4) (ε/4) m Y)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (fit : g ≤ h) (large : 2*Y ≤ lg (root d t)) :
    Quoted (request d e f g t (1+2*m)) := by
  obtain ⟨u,_,ok⟩ := root_for (P:=fun _ _ _ _ => True) H (m:=m) (Y:=Y)
    (fun a b c ap bp cp r x lo hi pos tall ea ec gap => by
      obtain ⟨u,g⟩ := supply a b c ap bp cp r x lo hi pos tall ea ec gap
      exact ⟨u,trivial,g⟩) hd he hf hg fit large
  exact ⟨u,ok⟩

structure Orders (A B γ : ℝ) (d e f h t N D G : ℕ) : Prop where
  hd : 0 < d
  he : 0 < e
  hf : 0 < f
  short : e ≤ d
  small : e ≤ f
  power : 0 < t
  win : Window N B ((A*B/(A+B)-γ)/4) d f h
  large : Named.price D G ≤ root d t
  quote : ∀ g, 0 < g → g ≤ h → Quoted (request d e f g t D)

/-- The same table works for every tensor power and every setup budget.
Choose the power only after bounding the cost of the table algorithm. -/
theorem stable_orders (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) :
    ∃ (s : Supplier) (D : ℕ), ∀ t G : ℕ, 0 < t → ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    Orders A B γ d e f (measured N f) t N D G ∧
      ∀ g, 0 < g → g ≤ measured N f → s.Served (request d e f g t D) := by
  obtain ⟨δ,ρ,ε,hδ,small,grow⟩ := all_measured ha hb hg gap
  have hp : 0 < ε := by
    obtain ⟨N,now,large⟩ := ((grow 1 (by decide)).and (eventually_ge_atTop 1)).exists
    have hn : 1 ≤ (N:ℝ) := by exact_mod_cast large
    obtain ⟨_,_,_,_,_,_,H⟩ := now 1 (by decide)
      (by rw [Nat.cast_one];exact one_le_rpow hn hg)
    exact H.gap
  obtain ⟨s,Y,supply⟩ := fixed_supplier (δ:=δ/4) (ε:=ε/4) (by positivity) (by linarith)
    (by positivity)
  let D := 1+2*s.rate
  refine ⟨s,D,?_⟩
  intro t G ht
  filter_upwards [grow t ht,Backend.big_root ha ht (Named.price D G),
    Backend.big_root ha ht ⌈(2:ℝ)^(2*Y)⌉₊] with N current bill length
  intro e he le d f
  obtain ⟨hd,hf,short,small,w,y,H⟩ := current e he le
  have large : 2*Y ≤ lg (root d t) := by
    have peak := (Nat.le_ceil ((2:ℝ)^(2*Y))).trans (Nat.cast_le.mpr length)
    exact (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
      ((by positivity : (0:ℝ)<(2:ℝ)^(2*Y)).trans_le peak)).mpr peak
  have hit (g : ℕ) (pg : 0 < g) (gl : g ≤ measured N f) :
      s.Served (request d e f g t D) :=
    root_for (P:=fun a b c u => s.offer a b c = some u) H
      (m:=s.rate) (Y:=Y) supply hd he hf pg gl large
  exact ⟨⟨hd,he,hf,short,small,ht,w,bill,fun g pg gl => (hit g pg gl).quoted⟩,hit⟩

theorem supplied_orders (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (ht : 0 < t) (G : ℕ) :
    ∃ (s : Supplier) (D : ℕ), ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    Orders A B γ d e f (measured N f) t N D G ∧
      ∀ g, 0 < g → g ≤ measured N f → s.Served (request d e f g t D) := by
  obtain ⟨s,D,j⟩ := stable_orders ha hb hg gap
  exact ⟨s,D,j t G ht⟩

theorem orders (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (ht : 0 < t) (G : ℕ) :
    ∃ D, ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    Orders A B γ d e f (measured N f) t N D G := by
  obtain ⟨s,D,h⟩ := supplied_orders ha hb hg gap ht G
  refine ⟨D,?_⟩
  filter_upwards [h] with N good
  exact fun e he le => (good e he le).1

end
end ThinMatmul.WordRAM
