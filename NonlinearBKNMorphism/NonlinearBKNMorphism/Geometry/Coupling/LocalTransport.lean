import NonlinearBKNMorphism.Geometry.Coupling.WeightedTransport
import NonlinearBKNMorphism.Geometry.Coupling.LocalExtension

/-!
# Local constancy of the mean under horizontal differentiation

A cutoff over a neighborhood of the whole fiber lets us use the
transport formula on locally defined functions.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor MeasureTheory Set Filter
open scoped Topology ContDiff Manifold

variable {A B V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [FiniteDimensional ℝ V]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

local notation "m" => (Module.finrank ℝ V / 2)
local notation "eV" => Module.finBasis ℝ V

open FiberTransport

variable {F : ∀ s, SymplecticSlice V Y f s W} {q : OpenPartialHomeomorph S B}

open RelativePatch

variable [FiniteDimensional ℝ B] [T2Space S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

theorem local_derivative_mean_zero
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)
    (cov : HasRelativeCovers (B := B) F)
    {g : X → ℝ} {U : Set S} (ho : IsOpen U) (ht : s ∈ U)
    (hg : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g (f ⁻¹' U))
    (v : B) (R : X → A) (hr : ∀ x, f x = s → LiftCondition f W x v (R x))
    (hz : ∀ t ∈ U, (∫ y, g ((F t).incl y) ∂(F t).measure) = 0) :
    (∫ y, D A ℝ g ((F s).incl y) (R ((F s).incl y)) ∂(F s).measure) = 0 := by
  obtain ⟨q,hq,⟨C⟩⟩ := cov s
  obtain ⟨h,hh,he⟩ := extend_near_fiber hf hg ho ht
  have hm : ∀ᶠ t in 𝓝 s, (∫ y, h ((F t).incl y) ∂(F t).measure) = 0 := by
    filter_upwards [he,ho.eventually_mem ht] with t h₁ h₂
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y =>
      (h₁ _ ((F t).projects y)).symm)).trans (hz t h₂)
  refine Eq.trans ?_ (C.derivative_mean_zero hf hs hc hh hq v R hr hm)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hw : g =ᶠ[𝓝 ((F s).incl y)] h := by
    have hy : ContinuousAt f ((F s).incl y) := hf.continuous.continuousAt
    rw [← (F s).projects y] at he
    filter_upwards [hy.eventually he] with x hx
    exact hx x rfl
  exact DFunLike.congr_fun (hw.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ))) _

end NonlinearBKNMorphism.Coupling.Global


