import NonlinearBKNMorphism.Geometry.Coupling.ClosedCurvature
import NonlinearBKNMorphism.Geometry.Coupling.ParallelField
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

/-!
# Minimal coupling on a proper bundle

A closed inducing form supplies Hamiltonians for the actual curvature.
Consequently the normalized comoment and its closed coupling form both
exist, with a unique closed difference form on the base.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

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

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance properCouplingBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance properCouplingRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance properCouplingModelMeasure : MeasurableSpace V := borel V
local instance properCouplingFiberMeasure : MeasurableSpace Y := borel Y
local instance properCouplingModelBorel : BorelSpace V := ⟨rfl⟩
local instance properCouplingFiberBorel : BorelSpace Y := ⟨rfl⟩

local notation "E" => B × V

variable {Ω : Subfibrations.TwoForm (B × V) X}
    (hp : IsProperMap P.f)
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (hw : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

include hp ind hw hc in
theorem closed_curvature_in_domain {M : FiberComoment B V P.f}
    (hn : FiberNormalized P g H M) : CurvatureInDomain H M := by
  intro s a b
  have : CompactSpace Y := RealFiber.compact P hp s
  let F := RealFiber.slice P g H s
  let u := curvaturePrimitive P H Ω s a b
  have hx (y : Y) : P.f (F.incl y) ∈ (chartAt B s).source := by
    rw [F.projects]
    exact mem_chart_source _ _
  have hd (y : Y) := closed_curvature_primitive P g H ind hw hc (hx y) a b
  have hu (y : Y) : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u (F.incl y) :=
    (hd y).1.mdifferentiableAt (by simp)
  have hf (y : Y) : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) F.incl y :=
    (F.smooth y).mdifferentiableAt (by simp)
  rw [hn.1]
  apply (F.mem_hamiltonians _).mpr
  refine ⟨?_,u ∘ F.incl,fun y => (hu y).comp y (hf y),?_⟩
  · intro x
    exact curvature_vertical_at P H (s := s) (x := x.val) (by rw [x.property]; exact mem_chart_source _ _) a b
  intro y
  unfold D
  rw [mfderiv_comp y (hu y) (hf y)]
  ext v
  have h₁ := curvature_vertical_at P H (hx y) a b
  have h₂ := F.vertical P.smooth y v
  have he := (ind.restricts (F.incl y) ⟨_,h₁⟩ ⟨_,h₂⟩).trans
    ((connectionTwo_induces g H).restricts _ ⟨_,h₁⟩ ⟨_,h₂⟩).symm
  exact ((hd y).2 _ h₂).trans (congrArg Neg.neg he)

variable [ConnectedSpace Y]

include hp ind hw hc in
/-- The extension is allowed to have an arbitrary horizontal block.
Its deviation from the normalized coupling form descends to the base. -/
theorem existsUnique_proper_coupling :
    ∃! M : FiberComoment B V P.f,
      FiberNormalized P g H M ∧ RelativeLaw g M ∧ M.ParallelField H ∧
      FiberEquivariant P g H M ∧
      ∃! C : X → Coupling.TwoForm B,
        M.Represents H C ∧ Subfibrations.SmoothTwo (couplingTwo g H C) ∧
        Subfibrations.ClosedTwo (couplingTwo g H C) ∧
        ∃! ζ : Subfibrations.TwoForm B S,
          Subfibrations.SmoothTwo ζ ∧ Subfibrations.ClosedTwo ζ ∧
          Ω - couplingTwo g H C = Subfibrations.pullTwo E P.f ζ := by
  have hp' := Subfibrations.RestrictedMetric.preserves_of_closed P Ω hw hc ind
  obtain ⟨M,⟨hn,hl,hp₀,he⟩,hu⟩ := existsUnique_proper_comoment P g H hp hp'
  have h := closed_curvature_in_domain P g H hp ind hw hc hn
  refine ⟨M,⟨hn,hl,(FiberComoment.parallel_iff_field (P := P)).mp hp₀,he,?_⟩,?_⟩
  · exact ⟨h.form,⟨h.represents,h.smooth hl,h.closed hp' hl hp₀,
      h.unique_correction hp' hl hp₀ ind hw hc⟩,fun _ ha => h.unique ha.1⟩
  · exact fun N hN => hu N ⟨hN.1,hN.2.1,hN.2.2.1.parallel,hN.2.2.2.1⟩

end NonlinearBKNMorphism.Coupling.Global
