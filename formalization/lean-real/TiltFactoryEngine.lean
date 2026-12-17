import TiltFactoryTotal
import TiltEmit

/-! The same nested search with metered readers. The duplicate-free
content of the bill is not needed. It is the sum over trials, with
all multiplicities and the original order of the minimum operation. -/
set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 600000
namespace ThinMatmul.Cascade.Compile.Guarded.First
variable {n u v L t a b D M K : ℕ}

namespace StationSeed
variable {X : Type}

def select (a b K : ℕ) (l : List X) (f : X → Option (Candidate a b K) × ℕ) :=
  let r := l.map f
  (least K (r.map Prod.fst),(r.map Prod.snd).sum)

theorem select_eq (l : List X) (f : X → Option (Candidate a b K) × ℕ)
    (g : X → Option (Candidate a b K)) (c : X → ℕ)
    (ok : ∀ x ∈ l, f x = (g x,c x)) :
    select a b K l f = (least K (l.map g),(l.map c).sum) := by
  have h : l.map f = l.map (fun x => (g x,c x)) := List.map_congr_left ok
  simp only [select,h,List.map_map,Function.comp_def]

variable (deg : CoversSeeds L D) (g : Stations n u v t L) (a b K M : ℕ) (hm : M^2 ≤ n)

def pickOne (s : Three n u v t) :=
  select a b K (trials [n,u,v] (a*b)) fun xs =>
    let y := seedTrial deg g M hm s (a*b) a b xs
    (y.1.bind (accept K),y.2)

theorem pickOne_eq (s : Three n u v t) :
    pickOne deg g a b K M hm s =
      (pick K (g.execute M hm s.1 s.2.1 s.2.2) [n,u,v] a b,
       ((trials [n,u,v] (a*b)).map (seedCharge deg g M hm s a b)).sum) := by
  unfold pickOne pick
  refine select_eq _ _ _ _ ?_
  intro xs hit
  rw [seedTrial_eq deg g M hm s a b hit]

def walk := select a b K (grids n u v t) (pickOne deg g a b K M hm)

private theorem programs_eq :
    g.programs M hm =
      (grids n u v t).map (fun s => g.execute M hm s.1 s.2.1 s.2.2) := by
  simp only [Stations.programs,grids,cross,List.map_flatMap,List.map_map,Function.comp_def]

theorem walk_eq :
    walk deg g a b K M hm = (g.test a b K M hm,each (seedCharge deg) g a b M hm) := by
  unfold walk Stations.test each
  rw [programs_eq,List.map_map]
  exact select_eq _ _ _ _ (fun s _ => pickOne_eq deg g a b K M hm s)

def allTilts :=
  select a b K (List.range (n+1)) fun m =>
    if e : m^2 ≤ n then walk deg g a b K m e else (none,1)

theorem allTilts_eq :
    allTilts deg g a b K = (g.loop a b K,tilts (seedCharge deg) g a b) := by
  unfold allTilts Stations.loop tilts
  refine select_eq _ _ _ _ ?_
  intro m _
  split
  · exact walk_eq deg g a b K m _
  · rfl

end StationSeed

namespace Engine
variable (g : Engine t L) (deg : CoversSeeds L D) (a b K : ℕ)

def seedGet :=
  StationSeed.select a b K (List.range ((a*b).log2+1)) fun n =>
    if h : g.start ≤ n then StationSeed.allTilts deg (g.ready n h) a b K else (none,1)

theorem seedGet_eq : g.seedGet deg a b K = (g.get a b K,total (seedCharge deg) g a b) := by
  unfold seedGet get total
  refine StationSeed.select_eq _ _ _ _ ?_
  intro n _
  split
  · exact StationSeed.allTilts_eq deg _ a b K
  · rfl

def seedBuild : Straight.Output a b K × ℕ :=
  let p := g.seedGet deg a b K
  let out := match p.1 with
    | none => fallback a b K
    | some r => if price r ≤ 2*(a*K*b) then crop r else fallback a b K
  (out,p.2)

theorem seedBuild_eq :
    g.seedBuild deg a b K = (g.build a b K,total (seedCharge deg) g a b) := by
  unfold seedBuild
  rw [seedGet_eq]
  rfl

theorem seedBuild_cost (ha : 0 < a) (hb : 0 < b) :
    (g.seedBuild deg a b K).1 = g.build a b K ∧
      (g.seedBuild deg a b K).2 ≤ bill (seedLimit L D) (a*b) := by
  rw [seedBuild_eq]
  exact ⟨rfl,seedCharge_total deg g ha hb⟩

end Engine
end ThinMatmul.Cascade.Compile.Guarded.First
