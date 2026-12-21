import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalCover

/-!
# A metric on the relative anticanonical bundle

The globally defined function `u` is the logarithm of the ratio of a
given positive metric on the determinant to the volume metric of `g`.
The metric changes by the factor `exp u` while the transition functions
and the first Chern class are unchanged.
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
  (hD : RealizesDbar P D) (i j k : X) {x : X}

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open MetricChart Subfibrations Coupling.Global

variable (g : FiberwiseKahlerMetric P)


variable (u : X → ℝ) (hu : ContMDiff 𝓘(ℝ,B × E) 𝓘(ℝ,ℝ) ∞ u)

/-- Local weight for the new determinant metric, in logarithms. -/
def adjustedLog (y : B × E) : ℝ :=
  logGram g (C.product hC i) y + u ((C.atPoint i).e.symm y)

/-- The vertical Chern curvature of the given metric is proportional to
the Kähler form. This requires no Ricci equation for the volume of `g`. -/
def PositiveDensity (l : ℝ) : Prop :=
  ∀ (i : X) (y : B × E), y ∈ (C.atPoint i).e.target → ∀ a b : E,
    -(4 * Real.pi)⁻¹ * levi (fun z => adjustedLog C hC i g u (y.1,z)) y.2 ![a,b] =
      l * omega (C.product hC i) g y a b

include hu in
theorem adjustedLog_smooth {y : B × E} (hy : y ∈ (C.atPoint i).e.target) :
    ContDiffAt ℝ ∞ (adjustedLog C hC i g u) y :=
  (logGram_smooth g (C.product hC i) hy).add
    (contMDiffAt_iff_contDiffAt.mp ((hu _).comp y ((C.product hC i).invAt hy)))

include hu in
theorem adjustedLog_vertical {l : ℝ} (h : PositiveDensity C hC g u l)
    {y : B × E} (hy : y ∈ (C.atPoint i).e.target) (a b : E) :
    -(4 * Real.pi)⁻¹ * levi (adjustedLog C hC i g u) y ![(0,a),(0,b)] =
      l * omega (C.product hC i) g y a b := by
  rw [← h i y hy a b]
  symm
  let p := fun z : E => (y.1,z)
  have hc : ContDiffAt ℂ ∞ p y.2 := contDiffAt_const.prodMk contDiffAt_id
  have hd (v : E) : fderiv ℝ p y.2 v = (0,v) := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (x := y.2) y.1).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) y.2)
    exact DFunLike.congr_fun h.fderiv v
  change -(4 * Real.pi)⁻¹ * levi (adjustedLog C hC i g u ∘ p) y.2 ![a,b] = _
  rw [levi_pull (g := p) (adjustedLog_smooth C hC i g u hu hy) hc,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext r
  fin_cases r
  · exact hd a
  · exact hd b

variable [IsManifold 𝓘(ℂ,B × E) 1 X]


/-- The relative anticanonical bundle with the rescaled metric. -/
def adjustedAtlas : Bochner.Line.Atlas (B × E) X := {
  detAtlas C hC hD g with
  h j x := density C hC j g x * Real.exp (u x)
  pos j x hx := mul_pos (density_pos C hC j g hx) (Real.exp_pos _)
  smooth j x hx := (density_smooth C hC j g hx).mul
    ((contMDiffAt_iff_contDiffAt.mpr (Real.contDiff_exp.contDiffAt)).comp x (hu x))
  metric j k x hj hk := by
    rw [density_change C hC j k g hj hk]
    exact mul_right_comm _ _ _ }

theorem adjustedAtlas_exact :
    ExactTwo ((adjustedAtlas C hC hD g u hu).c₁ - (detAtlas C hC hD g).c₁) :=
  Bochner.Line.Atlas.c₁_metric_exact _ _ rfl rfl

/-- The full Chern form in any adapted chart, evaluated on arbitrary
tangent vectors. -/
theorem adjusted_chart (hi : x ∈ (C.atPoint i).e.source) (v w : B × E) :
    (adjustedAtlas C hC hD g u hu).c₁ x ![v,w] = -(4 * Real.pi)⁻¹ *
      levi (adjustedLog C hC i g u) ((C.atPoint i).e x)
        ![realD (B × E) (B × E) (C.atPoint i).e x v,
          realD (B × E) (B × E) (C.atPoint i).e x w] := by
  let _ := complexAtlasSmooth (B × E) X
  let c := C.atPoint i
  have hc := holomorphic_smoothOn c.e.open_source (g := c.e)
    (fun _ hz => (chart_holomorphic C hD i hz).mdifferentiableWithinAt)
  have hs := c.e.open_source.mem_nhds hi
  have he : (adjustedAtlas C hC hD g u hu).logWeight i =ᶠ[𝓝 x]
      adjustedLog C hC i g u ∘ c.e := by
    filter_upwards [hs] with p hp
    change Real.log (density C hC i g p * Real.exp (u p)) =
      logGram g (C.product hC i) (c.e p) + u (c.e.symm (c.e p))
    rw [Real.log_mul (density_pos C hC i g hp).ne' (Real.exp_pos _).ne',Real.log_exp,c.e.left_inv hp]
    rfl
  have hk := adjustedLog_smooth C hC i g u hu (c.e.map_source hi)
  rw [(adjustedAtlas C hC hD g u hu).c₁_eq_ddc (i := i) hi]
  have h := ddc_local he hk (hc.contMDiffAt hs) ((hC i).contMDiffAt hs)
  change _ * (show (B × E) [⋀^Fin 2]→L[ℝ] ℝ from
    ddc (B × E) ((adjustedAtlas C hC hD g u hu).logWeight i) x) ![v,w] = _
  rw [h, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext r
  fin_cases r <;> rfl


theorem adjusted_restricts {l : ℝ} (h : PositiveDensity C hC g u l)
    (x : X) (a b : verticalSpace B E P.f x) :
    (adjustedAtlas C hC hD g u hu).c₁ x ![a.val,b.val] = l * g.omegaRel.form x a b := by
  have hx := C.mem x
  have hh := adjusted_chart C hC hD x g u hu hx
    (realRepresentative x (graph10 P x a)).val (realRepresentative x (graph10 P x b)).val
  rw [total_vertical C hC x hx,total_vertical C hC x hx,
    adjustedLog_vertical C hC x g u hu h ((C.atPoint x).e.map_source hx),
    realRepresentative_graph10,realRepresentative_graph10] at hh
  refine hh.trans (congrArg (l * ·) ?_)
  have eq := omega_frame g (C.product hC x) hx (graph10 P x a) (graph10 P x b)
  rw [realRepresentative_graph10,realRepresentative_graph10] at eq
  exact eq

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
