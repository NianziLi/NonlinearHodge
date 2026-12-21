import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# Exterior degree of a smooth real two-form

The inverse Hermitian metric contracts a smooth two-form continuously, even
when the unitary frames are chosen independently at each point. Compactness
then gives integrability of the normalized contraction. Neither statement
requires the fundamental form to be closed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory TopologicalSpace Coupling
open scoped Manifold ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    {α β : Subfibrations.TwoForm B S}

local instance twoFormDegreeBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance twoFormDegreeDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The trace is continuous without any regularity assumption on the chosen frame. -/
theorem continuous_two_trace (hα : Subfibrations.SmoothTwo α) :
    Continuous (fun s => contraction (unitaryFrame Ω hΩ s)
      (fun a b => Global.val α s ![a,b])) := by
  have hu : ContinuousHermitian (unitaryFrame Ω hΩ) :=
    (baseMetric Ω hΩ).hermitian (unitaryFrame_spec Ω hΩ)
  have hc := Graphs.continuousForm_of_smooth (E := B) (X := S) (Ω := α) hα
  apply hu.contraction (fun s => Graphs.Hamiltonian.bilinear (Global.val α s))
  · intro s v
    exact (Global.val α s).map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)
  · intro s p q hp hq
    exact Graphs.ContinuousForm.eval hc (p := id) (v := fun y => p y)
      (w := fun y => q y) hp hq

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

local notation "vol" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) (Module.finrank ℂ B)

/-- The exterior degree of a two-form relative to the Hermitian form Ω. -/
def twoDegree (α : Subfibrations.TwoForm B S) : ℝ :=
  wedgeDegree Ω hΩ (fun s a b => Global.val α s ![a,b])

/-- The normalized trace computes the exterior degree in positive dimension. -/
theorem twoDegree_eq_integral (hn : 0 < Module.finrank ℂ B)
    (α : Subfibrations.TwoForm B S) :
    twoDegree Ω hΩ α = ∫ s, contraction (unitaryFrame Ω hΩ s)
      (fun a b => Global.val α s ![a,b]) / (Module.finrank ℂ B : ℝ) ∂vol :=
  wedgeDegree_eq_degree hΩ hn _

theorem twoDegree_smul (hn : 0 < Module.finrank ℂ B)
    (r : ℝ) (α : Subfibrations.TwoForm B S) :
    twoDegree Ω hΩ (r • α) = r * twoDegree Ω hΩ α := by
  rw [twoDegree_eq_integral Ω hΩ hn, twoDegree_eq_integral Ω hΩ hn, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [contraction]
  rw [← mul_div_assoc, Finset.mul_sum]
  rfl

variable [CompactSpace S]

/-- The normalized trace of a smooth two-form is integrable on a compact base. -/
theorem integrable_two_trace (hα : Subfibrations.SmoothTwo α) :
    Integrable (fun s => contraction (unitaryFrame Ω hΩ s)
      (fun a b => Global.val α s ![a,b]) / (Module.finrank ℂ B : ℝ)) vol := by
  let : IsLocallyFiniteMeasure vol := (baseMetric Ω hΩ).locallyFinite _ _
  exact ((continuous_two_trace Ω hΩ hα).div_const _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem twoDegree_sub (hn : 0 < Module.finrank ℂ B)
    (hα : Subfibrations.SmoothTwo α) (hβ : Subfibrations.SmoothTwo β) :
    twoDegree Ω hΩ (α - β) = twoDegree Ω hΩ α - twoDegree Ω hΩ β := by
  rw [twoDegree_eq_integral Ω hΩ hn, twoDegree_eq_integral Ω hΩ hn,
    twoDegree_eq_integral Ω hΩ hn,
    ← integral_sub (integrable_two_trace Ω hΩ hα) (integrable_two_trace Ω hΩ hβ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [contraction]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  rfl

theorem twoDegree_addScaled (hn : 0 < Module.finrank ℂ B)
    (hα : Subfibrations.SmoothTwo α) (hβ : Subfibrations.SmoothTwo β) (t : ℝ) :
    twoDegree Ω hΩ (α + t • β) = twoDegree Ω hΩ α + t * twoDegree Ω hΩ β := by
  rw [twoDegree_eq_integral Ω hΩ hn, twoDegree_eq_integral Ω hΩ hn,
    twoDegree_eq_integral Ω hΩ hn, ← integral_const_mul,
    ← integral_add (integrable_two_trace Ω hΩ hα)
      ((integrable_two_trace Ω hΩ hβ).const_mul t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [contraction]
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rfl

end NonlinearBKNMorphism.Bochner
