import ThinMatmul.MultiOrient
import ThinMatmul.PopulationResources

/-! Actual output classes for one mirrored pair of root families.
A job changes the output on exactly the rounded number of exchanges.
The class whose output is already the shortened leg stays unchanged. -/
namespace ThinMatmul.MultiState
open ThinMatmul.Population
universe u
variable {K : Type u} {n k L i j : Nat} {d e f : Dots} {l m v w : List Shape}

theorem Paired.add (p : Paired K L n k i d e l m) (q : Paired K L n k j e f v w) :
    Paired K L n k (i+j) d f (l ++ v) (m ++ w) :=
  (p.more v).trans ((q.more m).reorder List.perm_append_comm List.perm_append_comm)

def pool (a : Pop) (x y z : Nat) :=
  List.replicate a.x (rootX y z) ++ List.replicate a.y (rootY x z) ++
    List.replicate a.z (rootZ x y)

namespace Ready
variable {J : Job} {x y z : Nat} (pts : Available K n k)
include pts

theorem firstY (ok : Ready L n J z x y) (d : Dots) (reads : J.reads = true) :
    Paired K L n k 2 d (d.doPair J n k)
      (List.replicate J.size (rootY (x+J.move.h) z))
      (List.replicate (J.size - swaps J) (rootY x z) ++ List.replicate (swaps J) (rootX y z)) := by
  simpa [before,after,rootX,rootY,rootZ,Shape.turn,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using ok.first pts d reads

theorem firstZ (ok : Ready L n J y x z) (d : Dots) (reads : J.reads = true) :
    Paired K L n k 2 d (d.doPair J n k)
      (List.replicate J.size (rootZ (x+J.move.h) y))
      (List.replicate (J.size - swaps J) (rootZ x y) ++ List.replicate (swaps J) (rootX y z)) := by
  simpa [before,after,rootX,rootY,rootZ,Shape.turn,Shape.reflect,mirror,Nat.add_assoc,
    Nat.add_comm,Nat.add_left_comm] using (ok.first pts d reads).swap

theorem secondXY (ok : Ready L n J z y x) (d : Dots) (reads : J.reads = true) :
    Paired K L n k 2 d (d.doPair J n k)
      (List.replicate J.size (rootX (y+J.move.h) z))
      (List.replicate (J.size - swaps J) (rootX y z) ++ List.replicate (swaps J) (rootY x z)) := by
  simpa [before,after,rootX,rootY,rootZ,Shape.turn,Shape.reflect,mirror,Nat.add_assoc,
    Nat.add_comm,Nat.add_left_comm] using (ok.second pts d reads).swap

theorem secondXZ (ok : Ready L n J y z x) (d : Dots) (reads : J.reads = true) :
    Paired K L n k 2 d (d.doPair J n k)
      (List.replicate J.size (rootX y (z+J.move.h)))
      (List.replicate (J.size - swaps J) (rootX y z) ++ List.replicate (swaps J) (rootZ x y)) := by
  simpa [before,after,rootX,rootY,rootZ,Shape.turn,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using ok.second pts d reads

theorem secondZY (ok : Ready L n J x y z) (d : Dots) (reads : J.reads = false) :
    Paired K L n k 2 d (d.doPair J n k)
      (List.replicate J.size (rootZ x (y+J.move.h)))
      (List.replicate (J.size - swaps J) (rootZ x y) ++ List.replicate (swaps J) (rootY x z)) :=
  ok.width pts d reads

theorem secondYZ (ok : Ready L n J x z y) (d : Dots) (reads : J.reads = false) :
    Paired K L n k 2 d (d.doPair J n k)
      (List.replicate J.size (rootY x (z+J.move.h)))
      (List.replicate (J.size - swaps J) (rootY x z) ++ List.replicate (swaps J) (rootZ x y)) := by
  simpa [before,after,rootX,rootY,rootZ,Shape.reflect,mirror,Nat.add_assoc,
    Nat.add_comm,Nat.add_left_comm] using (ok.width pts d reads).swap
end Ready
end ThinMatmul.MultiState
