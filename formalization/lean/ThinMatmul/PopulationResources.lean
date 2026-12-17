import ThinMatmul.MultiPairs
import ThinMatmul.PopulationReserve

/-!
Common schedule interface for the tensor history and the numerical
estimates. Each job runs on one family and then its mirror. A right
fold processes the earliest move first.
-/
namespace ThinMatmul.Population

def Turn.jobs (a : Turn) : List Job := [a.secondOther,a.secondX,a.firstZ,a.firstY]

theorem Turn.jobs_mem {a : Turn} {J : Job} (h : J ∈ a.jobs) : J ∈ a.all := by
  simp only [Turn.jobs,Turn.all,Turn.width,List.mem_append,List.mem_cons,List.not_mem_nil] at *
  grind

end ThinMatmul.Population

namespace ThinMatmul.MultiState
open ThinMatmul.Population

def Dots.doAll (d : Dots) (l : List Job) (n k : Nat) :=
  l.foldr (fun J d => d.doPair J n k) d

theorem Dots.doAll_nil (d : Dots) (n k : Nat) : d.doAll [] n k = d := rfl

theorem Dots.doAll_cons (d : Dots) (J : Job) (l : List Job) (n k : Nat) :
    d.doAll (J::l) n k = (d.doAll l n k).doPair J n k := rfl

theorem Dots.doAll_append (d : Dots) (l r : List Job) (n k : Nat) :
    d.doAll (l++r) n k = (d.doAll r n k).doAll l n k := by
  simp only [Dots.doAll,List.foldr_append]

end ThinMatmul.MultiState
