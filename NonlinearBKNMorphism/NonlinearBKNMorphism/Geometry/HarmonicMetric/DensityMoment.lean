import NonlinearBKNMorphism.Geometry.HarmonicMetric.DensityHorizontal
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoNormalization
import NonlinearBKNMorphism.Geometry.HarmonicMetric.GeneratorBracket

/-!
# Normalization of the moment for an invariant positive density

The infinitesimal action of the Higgs generators preserves both the
original Kähler volume and its invariant rescaling. The bracket formula
therefore applies to the latter, whose curvature is specified by the
vertical positivity hypothesis.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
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
  (i : X)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Coupling Coupling.Global Graphs.Hamiltonian MetricChart

local instance adjustedNormDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  {R κ : X → Type*} [∀ x, AddCommGroup (R x)] [∀ x, Module ℂ (R x)]
  (c : (x : X) → Presentation g H θ θbar x F (L x) (R x) (κ x))
  (par : ∀ x, LocalParallel c x)
  {Ω : Subfibrations.TwoForm (B × E) X}
  (ind : Induces g H (fun x => bilinear (val Ω x)))
  (sm : Subfibrations.SmoothTwo Ω) (cl : Subfibrations.ClosedTwo Ω)

local notation "Q" => C.product hC i

open VectorField


local notation "G" => generatorCoeff C hC i θ θbar

variable (u : X → ℝ) (hu : ContMDiff 𝓘(ℝ,B × E) 𝓘(ℝ,ℝ) ∞ u)
  (inv : ∀ x v, realD (B × E) ℝ u x
    (realVertical P x (Graphs.Hamiltonian.intrinsic θ θbar x v)).val = 0)

include hu inv in
theorem adjusted_volume (v : B) {y : B × E} (hy : y ∈ (C.atPoint i).e.target)
    (h : PreservesVolume (logGram g Q) (G v) y) :
    PreservesVolume (adjustedLog C hC i g u) (G v) y := by
  refine ⟨h.smooth,h.hol,?_⟩
  filter_upwards [(C.atPoint i).e.open_target.eventually_mem hy,h.rate] with z hz hr
  refine (adjusted_deriv C hC g u hu i hz _ ?_).trans hr
  obtain ⟨p,hp,rfl⟩ := (C.atPoint i).e.surjOn hz
  let d := C.atPoint i
  have h₀ := (d.forward p hp).mdifferentiableAt one_ne_zero
  have h₁ := (d.inverse _ (d.e.map_source hp)).mdifferentiableAt one_ne_zero
  rw [generator_push C hC i θ θbar v hp]
  erw [realD_left_inv d.e hp h₀ h₁,d.e.left_inv hp]
  change realD (B × E) ℝ u p ((2:ℝ) • (realVertical P p
    (Graphs.Hamiltonian.intrinsic θ θbar p (baseAxis (P.f i) v (P.f p)))).val) = 0
  exact (map_smul (realD (B × E) ℝ u p) (2:ℝ)
    (show B × E from (realVertical P p
      (Graphs.Hamiltonian.intrinsic θ θbar p (baseAxis (P.f i) v (P.f p)))).val)).trans
    ((congrArg ((2:ℝ) • ·) (inv p _)).trans (smul_zero _))

include par ind sm cl hu inv in
theorem adjusted_potential (A : AlmostConnection P)
    (hb : SmoothConjugateField P θbar)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val))
    {l : ℝ} (hl : 0 < l) (ke : PositiveDensity C hC g u l)
    (h : (c i).FullEquations)
    (hc : ∀ a ∈ (c i).k, ∀ b ∈ (c i).k, ⁅a,b⁆ ∈ (c i).k)
    (v w : B)
    (hbr : curvature (horizontal C hC i A) (direction (P := P) i v) (direction (P := P) i w)
      =ᶠ[𝓝 ((C.atPoint i).e i)] vbracket (G (axisCoord (P.f i) (Complex.I • v)))
        (G (axisCoord (P.f i) (Complex.I • w)))) :
    realPotential c i ![v,w] = l⁻¹ * ((4 * Real.pi)⁻¹ * adjustedAction C hC g A u i v w) := by
  let y := (C.atPoint i).e i
  have hy := (C.atPoint i).e.map_source (C.mem i)
  let T := fun a : B => G (axisCoord (P.f i) (Complex.I • a))
  have ht (a : B) : PreservesVolume (adjustedLog C hC i g u) (T a) y :=
    adjusted_volume C hC i u hu inv _ hy (generator_volume C hC i c par ind sm cl hb hθ hU hy _)
  have e : adjustedAction C hC g A u i v w =
      determinantAction (adjustedLog C hC i g u) (vbracket (T v) (T w)) y := by
    unfold adjustedAction determinantAction
    rw [hbr.self_of_nhds,hbr.fderiv_eq]
  have hr := adjustedLog_vertical C hC i g u hu ke hy (T v y) (T w y)
  rw [potential_pair C hC i c h hc v w,e,
    PreservesVolume.bracket (adjustedLog_smooth C hC i g u hu hy) (ht v) (ht w),mul_neg,← neg_mul,hr,
    inv_mul_cancel_left₀ hl.ne']

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric

