import RamProbe

/-! Cache all the output addresses of each of the three linear maps
before using it as an atomic input to the next stage. -/
namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open FiniteFormula (grid)
variable {I O : Type} {P : Straight.Add I O} {m : ℕ}

namespace Probe
variable (p : Probe P m)

def collect : List O → List (O × Wire I) × ℕ
  | [] => ([],0)
  | x::l =>
    let a := p.inspect x
    let r := collect l
    ((x,a.1)::r.1,a.2+r.2)

theorem collect_ok (l : List O) :
    (p.collect l).1 = l.map (fun x => (x,P.out x)) ∧
    (p.collect l).2 ≤ m*l.length := by
  induction l with
  | nil => simp [collect]
  | cons x l ih =>
    rw [collect,List.map_cons,List.length_cons,mul_add,mul_one,add_comm (m*l.length)]
    exact ⟨by simp only [ih.1,p.output],Nat.add_le_add (p.access x) ih.2⟩

def cache [DecidableEq O] (s : Schedule O) : Straight.Add I O × ℕ :=
  let a := p.body
  let b := p.collect s.entries
  (⟨a.1,fun x => ScanCircuit.lookup x none b.1⟩,a.2+b.2)

theorem cache_ok [DecidableEq O] (s : Schedule O) : (p.cache s).1 = P ∧
    (p.cache s).2 ≤ 2*m*P.gates.length + m*s.size := by
  obtain ⟨a,b⟩ := p.collect_ok s.entries
  refine ⟨?_,Nat.add_le_add p.setup b⟩
  simp only [cache,p.gates,a]
  have out : (fun x => ScanCircuit.lookup x none (s.entries.map (fun i => (i,P.out i)))) =
      P.out := funext fun x => ScanCircuit.lookup_map _ _ _ (s.covers x)
  rw [out]

end Probe

structure View {a b c : ℕ} (P : MM a b c) (m : ℕ) where
  x : Probe P.x m
  y : Probe P.y m
  z : Probe P.z m

namespace View
variable {a b c : ℕ} {P : MM a b c} [DecidableEq P.W] (p : View P m)

def install : MM a b c × ℕ :=
  let x := p.x.cache P.wires
  let y := p.y.cache P.wires
  let z := p.z.cache (grid a c)
  (Bilinear.package P.wires P.nd x.1 y.1 z.1,x.2+y.2+z.2)

theorem install_ok : p.install.1 = P ∧ p.install.2 ≤ m*(2*P.work+a*c) := by
  obtain ⟨x,xs⟩ := p.x.cache_ok P.wires
  obtain ⟨y,ys⟩ := p.y.cache_ok P.wires
  obtain ⟨z,zs⟩ := p.z.cache_ok (grid a c)
  rw [size_grid] at zs
  refine ⟨by simp only [install,x,y,z];rfl,
    (Nat.add_le_add (Nat.add_le_add xs ys) zs).trans ?_⟩
  unfold Bilinear.work Bilinear.products
  exact le_of_eq (by ring)

omit [DecidableEq P.W] in
def base (P : MM a b c) : View P 1 := ⟨.leaf _,.leaf _,.leaf _⟩

end View
end ThinMatmul.WordRAM.Flat
