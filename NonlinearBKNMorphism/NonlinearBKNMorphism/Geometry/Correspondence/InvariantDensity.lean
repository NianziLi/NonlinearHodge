import NonlinearBKNMorphism.Geometry.Correspondence.DensityMean

/-!
# An invariant positive metric on the anticanonical bundle

Averaging a log density over the compact subgroup commutes with its
curvature. The reference density cancels from the curvature identity
and the resulting metric is invariant under the original subgroup.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open Coupling Coupling.Global ProjectiveMonodromy SuspendedMetric
open RicciVolume Subfibrations
open private coefficientLog coefficientLog_smooth from NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames
open scoped Manifold Topology ContDiff

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "C" => (MatrixMetric.group m : Type)


local notation "R" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℂ,V)
local notation "U₀" => 𝓘(ℝ,ℝ)

variable {g : Tensor L.Y} (hg : Kahler L.Y g)
    {w : L.Y.carrier → ℝ} (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : E ≃ₗ[ℂ] L.Y.model)

/-- Log ratio of the averaged density to the volume of the averaged tensor. -/
def correction (g : Tensor L.Y) (w : L.Y.carrier → ℝ) : L.Y.carrier → ℝ :=
  relativeLog L b m.form (m.averaged g) (m.meanLog (relativeLog L b g m.form w))

include hg hw in
theorem correction_regular : ContMDiff R U₀ ∞ (m.correction b g w) :=
  relativeLog_smooth L m.kahler (m.averaged_kahler hg) b
    (m.meanLog_smooth (relativeLog_smooth L hg m.kahler b hw))

include hg in
theorem correction_fixed (a : m.group) (y : Y) :
    m.correction b g w (L.act a.val y) = m.correction b g w y :=
  relativeLog_invariant L m.kahler (m.averaged_kahler hg) b a.property
    (m.averaged_stabilizer hg a.property) _ (m.meanLog_fixed _ a) y

include hg hw in
theorem average_density {l : ℝ} (hp : PositiveDensity L g w b l) :
    PositiveDensity L (m.averaged g) (m.correction b g w) b l := by
  intro φ z hφ hi u v
  let r := relativeLog L b g m.form w
  have hr : ContMDiff R U₀ ∞ r := relativeLog_smooth L hg m.kahler b hw
  have he : (fun x => coefficientLog L (m.averaged g) b φ x + m.correction b g w (φ x)) =ᶠ[𝓝 z]
      fun x => coefficientLog L m.form b φ x + m.meanLog r (φ x) := by
    filter_upwards [compare_coefficients L m.kahler (m.averaged_kahler hg) b hφ hi] with t ht
    rw [ht,add_assoc]
    rfl
  change -(4 * Real.pi)⁻¹ * levi (fun x => coefficientLog L (m.averaged g) b φ x +
    m.correction b g w (φ x)) z ![u,v] = _
  rw [levi_congr he,m.meanLog_levi hr b hφ hi,m.averaged_im hg,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  exact translated L hg m.kahler b hp a.property hφ hi u v

include hg hw in
theorem exists_invariant_density {l : ℝ} (hp : PositiveDensity L g w b l) :
    ∃ (f : Tensor L.Y) (u : L.Y.carrier → ℝ),
      Kahler L.Y f ∧ m.group ≤ stabilizer L f ∧
      ContMDiff R U₀ ∞ u ∧ (∀ a : m.group, ∀ y : Y, u (L.act a.val y) = u y) ∧
      PositiveDensity L f u b l :=
  ⟨m.averaged g, m.correction b g w, m.averaged_kahler hg, m.averaged_stabilizer hg,
    m.correction_regular hg hw b, m.correction_fixed hg b, m.average_density hg hw b hp⟩

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
