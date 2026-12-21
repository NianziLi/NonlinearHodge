import NonlinearBKNMorphism.Geometry.Correspondence.PresentationVelocity
import NonlinearBKNMorphism.Geometry.Correspondence.CompactDirections
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCompactRealForm
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalReductionCoefficients

/-!
# Comparison with the self-adjoint part of the original harmonic reduction

Both constructions split the same logarithmic derivative along the
compact real form. The flat connection has zero coefficients in the
flat frame. Its self-adjoint part is therefore the negative of the
coefficient of the compact connection in that frame.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000


namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)



open NzLean.NonlinearHarmonicMetrics Definition515
variable (p : L.G.AnalyticPresentation)

local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => ComplexManifold.model (ReductiveGroup.AnalyticPresentation.G p)
local notation "H" => ComplexManifold.carrier (ReductiveGroup.AnalyticPresentation.G p)


open NzLean.Algebra.RealFormDifferentialExtension (differential)
open ComplexFiberBundle.Geometry.HarmonicMetrics

local notation "K₀" => presentedGroup m p

theorem imaginary_part (hK : CompactRealFormVelocity p.G K₀)
    (U : Submodule ℝ A) [ChartedSpace U K₀] [LieGroup 𝓘(ℝ,U) ∞ K₀]
    (hi : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,A) ∞ (m.presentedGroup p).subtype)
    (hsplit : Function.Bijective (fun z : U × U =>
      differential U A (m.presentedGroup p).subtype z.1 + Complex.I • differential U A (m.presentedGroup p).subtype z.2))
    (v : E) :
    p.differential (m.conjugation.realLinear v - v) =
      (-2 : ℂ) • imaginaryProjection p.G K₀ U hsplit (p.differential v) := by
  apply m.conjugation.displacement p.differential.toContinuousLinearMap
  rintro x ⟨u,rfl⟩ y ⟨w,rfl⟩
  let a := p.differential (D m.algebra E m.group.subtype 1 u)
  let b := p.differential (D m.algebra E m.group.subtype 1 w)
  let d := differential U A (m.presentedGroup p).subtype
  let z := (realSplit p.G K₀ U hsplit).symm (a + Complex.I • b)
  have hz : a + Complex.I • b = d z.1 + Complex.I • d z.2 :=
    ((realSplit p.G K₀ U hsplit).apply_symm_apply _).symm
  have he : (d z.1,d z.2) = (a,b) :=
    (hK.2 (a + Complex.I • b)).unique
      ⟨CompactFormComparison.velocity p.G K₀ hi z.1,
       CompactFormComparison.velocity p.G K₀ hi z.2,hz⟩
      ⟨m.forward_velocity p u,m.forward_velocity p w,rfl⟩
  exact congrArg (Complex.I • ·) (congrArg Prod.snd he)

open private gauged_deriv from NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat
open private adjoint_in_chart from NonlinearBKNMorphism.Geometry.Correspondence.ComplexCommutator

theorem dualForm_localAlpha (hK : CompactRealFormVelocity p.G K₀)
    (U : Submodule ℝ A) [ChartedSpace U K₀] [LieGroup 𝓘(ℝ,U) ∞ K₀]
    (hi : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,A) ∞ (m.presentedGroup p).subtype)
    (hsplit : Function.Bijective (fun z : U × U =>
      differential U A (m.presentedGroup p).subtype z.1 + Complex.I • differential U A (m.presentedGroup p).subtype z.2))
    {a : B → H} {t : B} (ha : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,A) a t)
    (v : B) :
    p.differential (dualForm m.conjugation.realLinear (p.e.symm ∘ a) t v) =
      (-2 : ℂ) • localAlpha p.G K₀ U hsplit a t v := by
  let _ := p.realLie
  let _ : LieGroup 𝓘(ℂ,A) ∞ H := LieGroup.of_le le_top
  have hg : p.differential (gaugeForm E (p.e.symm ∘ a) t v) = localA p.G a t v := by
    rw [← p.symm_differential_gaugeForm ha v,ContinuousLinearEquiv.apply_symm_apply]
    exact (gauged_deriv ha v).symm
  have he (g : H) (x : A) : adjoint A g x = localAd p.G g x :=
    (adjoint_in_chart g x).symm
  unfold dualForm
  rw [p.differential_adjoint,m.imaginary_part p hK U hi hsplit,hg,
    Function.comp_apply,p.e.apply_symm_apply,he,map_smul]
  rfl

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
