import NonlinearBKNMorphism.Geometry.Subfibrations.GermComparison

/-!
Removal of the choice of source chart. The local formula uses the actual
source tangent direction and the actual base direction of the family
projection. Only the target product chart appears.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)

namespace ImmersedFamily

variable {F : ImmersedFamily (dolbeaultJ P D) E T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)


variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [IsScalarTower ℝ ℂ H]

open NonlinearHodge.PaperGeometry.LocalDolbeault

variable (F) (C : ProductChart P G)

/-- Fiber components of a section of the vertical pullback. -/
def readAlong (Z : ∀ t, P.T10 (F.u t)) (t : T) : G :=
  readCoord (fiberComponentD B V C.g (F.u t)) (Z t).val

/-- Read the antiholomorphic lift of a fixed base vector at varying
points of a single fiber. -/
def fixedLift (D : QuotientDbar P) (C : ProductChart P G) (x : X) (b : B) (z : G) : G :=
  let r := C.c.symm ((C.c x).1,z)
  readCoord (fiberComponentD B V C.g r) (Relative.antiRepresentative D r b)

/-- Dolbeault derivative computed in a target chart without source
coordinates. The tangent input is in the original model E. -/
def chartDbar (x : T) (h : F.u x ∈ C.c.source)
    (Z : ∀ t, P.T10 (F.u t)) (v : E) : P.T10 (F.u x) :=
  let d := Coupling.Global.D E G (F.readAlong C Z) x
  (C.frame h).symm (splitC false (d v) (d (Complex.I • v)) -
    delta true (fixedLift D C (F.u x) (F.π x v)) (C.g (F.u x)) (F.readAlong C Z x))

namespace FamilyChart
variable {F} (a : FamilyChart F R) {y : R}

omit [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] in
theorem lift_germ (hy : y ∈ a.domain C) (w : R) :
    (fun z => Relative.gamma D C a.s (a.p w) (a.p y,z)) =ᶠ[𝓝 (a.fiber C y)]
      fixedLift D C (F.u (a.c.symm y)) (F.π (a.c.symm y) (a.back y w)) := by
  let u := F.u (a.c.symm y)
  have hu : u ∈ C.c.source := hy.2
  have ht : ContinuousAt (fun z : G => ((C.c u).1,z)) (a.fiber C y) := by fun_prop
  have ht' : ((C.c u).1,a.fiber C y) ∈ C.c.target := C.c.map_source hu
  filter_upwards [ht.eventually (C.c.open_target.eventually_mem ht')] with z hz
  let r := C.c.symm ((C.c u).1,z)
  have hb : P.f r = P.f u := (C.projection hz).trans
    ((congrArg C.d.symm (C.over _ hu).2).trans (C.d.left_inv (C.over _ hu).1))
  have h : chartAt B a.s (P.f r) = a.p y := (congrArg (chartAt B a.s) hb).trans (a.base hy.1)
  have hu' : P.f r ∈ (chartAt B a.s).source := by
    rw [hb]
    exact a.maps _ (a.c.map_target hy.1)
  have hd : Relative.decode C a.s (a.p y,z) = r := by
    have he : C.g r = z := congrArg Prod.snd (C.c.right_inv hz)
    have hi : r ∈ C.c.source := C.c.map_target hz
    rw [← h,← he]
    exact Relative.decode_eq C a.s hi hu'
  rw [Relative.gamma,hd,a.project hy.1]
  unfold Relative.lifted
  rw [h]
  rfl

omit [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] in
theorem diff_iff (hy : y ∈ a.c.target) (Z : ∀ t, P.T10 (F.u t)) :
    DifferentiableAt ℝ (a.readSection C Z) y ↔
      MDifferentiableAt IE 𝓘(ℝ,G) (F.readAlong C Z) (a.c.symm y) := by
  constructor
  · intro h
    have h' : MDifferentiableAt IR 𝓘(ℝ,G) (a.readSection C Z) (a.c (a.c.symm y)) := by
      rw [a.c.right_inv hy]
      exact h.mdifferentiableAt
    refine (h'.comp _ ((a.chart hy).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [a.c.open_source.eventually_mem (a.c.map_target hy)] with t ht
    exact congrArg (F.readAlong C Z) (a.c.left_inv ht).symm
  · intro h
    exact mdifferentiableAt_iff_differentiableAt.mp
      (h.comp y ((a.inv hy).mdifferentiableAt (by simp)))

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] in
theorem source_eq (hy : y ∈ a.domain C) {Z : ∀ t, P.T10 (F.u t)}
    (hZ : MDifferentiableAt IE 𝓘(ℝ,G) (F.readAlong C Z) (a.c.symm y)) (w : R) :
    a.dbar C hy Z w = F.chartDbar C (a.c.symm y) hy.2 Z (a.back y w) := by
  have hd (v : R) : fderiv ℝ (a.readSection C Z) y v =
      Coupling.Global.D E G (F.readAlong C Z) (a.c.symm y) (a.back y v) := by
    have he := mfderiv_comp y hZ ((a.inv hy.1).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he
    exact DFunLike.congr_fun he v
  have he := (a.lift_germ C hy w).fderiv_eq (𝕜 := ℝ)
  unfold dbar chartDbar verticalDbar delta
  rw [hd,hd,a.back_I hy.1,he]
  rfl

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
