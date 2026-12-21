import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedFamily
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending a single smooth fiber potential

An arbitrary smooth function on one fiber extends to a globally smooth
function on the total space. A local extension suffices at each point
of the fiber, and outside it there is no constraint.
-/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance familyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

variable [IsManifold 𝓘(ℂ,B × E) 1 X]



namespace Slices

local notation "F" s => Fiber C hC hD s
local notation "j" => inc C hC hD

omit [IsManifold IM 1 X] in
theorem inclusion_hol (s : S) :
    MDifferentiable 𝓘(ℂ,E) IM (j s) := by
  intro x
  have hr := (smooth C hC hD s x).mdifferentiableAt (by simp)
  have d := ((mdifferentiableAt_iff (j s) x).mp hr).2
  rw [modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ] at d
  apply mdifferentiableAt_of_complex_realChartDerivative hr.continuousAt d
  intro v
  have h := complex C hC hD s x v
  unfold Coupling.Global.D mfderiv at h
  rw [ite_eq_left hr,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ] at h
  exact h

omit [IsManifold IM 1 X] in
theorem extend (s : S) (φ : (F s) → ℝ)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ u : X → ℝ, ContMDiff IR 𝓘(ℝ,ℝ) ∞ u ∧ u ∘ j s = φ := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace A X
  let T := fun x : X => {b : ℝ | ∀ z : (F s), j s z = x → b = φ z}
  have ht : ∀ x, Convex ℝ (T x) := by
    intro x b hb c hc a d _ _ he z hz
    rw [hb z hz,hc z hz,← add_smul,he,one_smul]
  have hl (x : X) : ∃ U ∈ 𝓝 x, ∃ g : X → ℝ,
      ContMDiffOn IR 𝓘(ℝ,ℝ) ∞ g U ∧ ∀ y ∈ U, g y ∈ T y := by
    by_cases hx : P.f x = s
    · let t : (F s) := (⟨x,hx⟩ : {z : X // P.f z = s})
      let c := (C.atPoint x).e
      let b := chartAt E t
      let l := fun y => (c y).2
      let U := c.source ∩ l ⁻¹' b.target
      have htl : ∀ z : (F s), b z = l (j s z) :=
        (coords C hC hD s).restrict t |>.snd
      have hs (y : X) (hy : y ∈ c.source) : ContMDiffAt IR 𝓘(ℝ,E) ∞ l y := by
        have h : ContMDiffAt IR IR ∞ c y :=
          (hC x).contMDiffAt (c.open_source.mem_nhds hy)
        exact contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd |>.comp y h
      have hm : x ∈ c.source := C.mem x
      have hl : l x ∈ b.target := by
        have e : b t = l x := htl t
        rw [← e]
        exact b.map_source (mem_chart_source E t)
      refine ⟨U,inter_mem (c.open_source.mem_nhds hm)
        ((hs x hm).continuousAt.preimage_mem_nhds (b.open_target.mem_nhds hl)),
        φ ∘ b.symm ∘ l,?_,?_⟩
      · let _ := complexAtlasSmooth E (F s)
        let _ := realAtlasOfComplex E (F s)
        intro y hy
        have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b.symm (l y) :=
          contMDiffOn_chart_symm.contMDiffAt (b.open_target.mem_nhds hy.2)
        exact ((hφ _).comp y (h.comp y (hs y hy.1))).contMDiffWithinAt
      · intro y hy z he
        have hz : z ∈ b.source := by
          change z ∈ ((coords C hC hD s).restrict t).r.source
          rw [((coords C hC hD s).restrict t).source]
          change j s z ∈ c.source
          rw [he]
          exact hy.1
        simp only [Function.comp_apply,← he,← htl z,b.left_inv hz]
    · refine ⟨(P.f ⁻¹' {s})ᶜ,
        (isClosed_singleton.preimage P.smooth.continuous).isOpen_compl.mem_nhds hx,
        fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy z he
      exact False.elim (hy (show P.f y = s from he ▸ inc_eq C hC hD s z))
  obtain ⟨u,hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local IR ht hl
  exact ⟨u,u.contMDiff,funext (fun z => hu _ z rfl)⟩

end Slices
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
