import NonlinearBKNMorphism.Geometry.Correspondence.ChernGerm
import NonlinearBKNMorphism.Geometry.Correspondence.PositiveDensity
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneMetric

/-!
# The anticanonical root of the hyperplane metric

The homogeneous representatives are coefficients of sections of
(det TY)^n in the preferred tangent coordinates of each point. In
a holomorphic chart the coefficients transform by the nth power of
the Jacobian determinant. This condition involves no metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Subfibrations Coupling.Global
open Graphs.Suspension.PathCover Graphs.Suspension.PathCover.RicciVolume
open HarmonicMetric.DetMetric RicciGenerator SuspendedMetric.Kahler
open scoped Manifold Topology ContDiff
open private coefficientLog coefficientLog_smooth smooth_parameter from
  NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames
open private real_derivative from NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler

universe u
attribute [local instance] realModel realTower realManifold

set_option maxHeartbeats 1200000
variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    {I : Type} [Fintype I] (c : Coordinates L.Y I)

local notation "Y" => L.Y.carrier
local notation "E" => L.Y.model
local notation "J" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)

def coordinateJac (φ : E → Y) (x : E) : E →L[ℂ] E := mfderiv J J φ x

/-- A projective embedding given by holomorphic sections of (det TY)^n.
The lift need not itself be smooth, since its tangent frame varies. -/
def AnticanonicalPower (n : ℕ) : Prop :=
  ∀ (φ : E → Y) (x : E), (∀ᶠ z in 𝓝 x, MDifferentiableAt J J φ z) →
    Function.Injective (D E E φ x) →
    ∃ t : E → V I, ContDiffAt ℂ ∞ t x ∧ ∀ᶠ z in 𝓝 x,
      c.lift (φ z) = (LinearMap.det (coordinateJac L φ z).toLinearMap ^ n) • t z

variable (g : SuspendedMetric.Tensor L.Y) (hg : SuspendedMetric.Kahler L.Y g)
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (b : T ≃ₗ[ℂ] L.Y.model)
    {n : ℕ} (hn : 0 < n) (hc : AnticanonicalPower L c n)

/-- Logarithmic ratio of the root metric to the Kähler volume. -/
def rootCorrection (n : ℕ) (y : Y) : ℝ :=
  (n : ℝ)⁻¹ * c.hyperplaneLog y - logVolume L g b y

include hg hn hc in
private theorem root_germ {φ : E → Y} {x : E}
    (hφ : ∀ᶠ z in 𝓝 x, MDifferentiableAt J J φ z)
    (hi : Function.Injective (D E E φ x)) :
    ∃ q : E → ℂ, ContDiffAt ℂ ∞ q x ∧ q x ≠ 0 ∧ ∀ᶠ z in 𝓝 x,
      coefficientLog L g b φ z + rootCorrection L c g b n (φ z) =
        (n : ℝ)⁻¹ * (c.hyperplaneLine.logWeight (φ x) (φ z) - Real.log (‖q z‖ ^ 2)) := by
  obtain ⟨t,ht,he⟩ := hc φ x hφ hi
  let U := c.hyperplaneFrame (φ x)
  let q := U ∘ t
  have hf (z : E) (h : c.lift (φ z) =
      (LinearMap.det (coordinateJac L φ z).toLinearMap ^ n) • t z) :
      U (c.lift (φ z)) = LinearMap.det (coordinateJac L φ z).toLinearMap ^ n * q z := by
    rw [h,map_smul]
    rfl
  have hq : q x ≠ 0 := by
    intro h
    apply c.hyperplaneFrame_ne (φ x)
    exact (hf x he.self_of_nhds).trans (by rw [h,mul_zero])
  refine ⟨q,U.contDiff.contDiffAt.comp x ht,hq,?_⟩
  have hop := hφ.self_of_nhds.continuousAt.eventually
    ((c.open_nonzero U).eventually_mem (c.hyperplaneFrame_ne (φ x)))
  filter_upwards [he,hop,hφ,smooth_parameter L hφ] with z hz hz' h₁ h₂
  let A := coordinateJac L φ z
  let d := LinearMap.det A.toLinearMap
  have hU : d ^ n * q z ≠ 0 := (hf z hz) ▸ (show U (c.lift (φ z)) ≠ 0 from hz')
  have hd : d ≠ 0 := by
    intro h
    apply hU
    rw [h,zero_pow hn.ne',zero_mul]
  have hq' : q z ≠ 0 := right_ne_zero_of_mul hU
  have ha : Function.Injective A :=
    LinearMap.ker_eq_bot.mp (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hd))
  have hv (a : E) : D E E φ z a = A a := real_derivative h₁ h₂ a
  have hlog : coefficientLog L g b φ z = logVolume L g b (φ z) + logJac A := by
    unfold coefficientLog
    simp_rw [hv]
    exact (logVolume_pull L g hg b _ ha).1
  have hu : c.hyperplaneLine.logWeight (φ x) (φ z) =
      n * logJac A + Real.log (‖q z‖ ^ 2) + c.hyperplaneLog (φ z) := by
    change Real.log (‖U (c.lift (φ z))‖ ^ 2 / ‖c.lift (φ z)‖ ^ 2) = _
    rw [Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hz'))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (c.nonzero _))),hf z hz,norm_mul,mul_pow,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (pow_ne_zero n hd)))
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hq')),norm_pow,← pow_mul,mul_comm n,
      pow_mul,Real.log_pow]
    rfl
  rw [hlog,rootCorrection,hu]
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

include hg hn hc in
theorem root_density
    (h : ∀ y a v, (g.eval (y,a,v)).im = c.hyperplaneLine.c₁ y ![a,v]) :
    PositiveDensity L g (rootCorrection L c g b n) b (n:ℝ)⁻¹ := by
  intro φ z hφ hi a v
  obtain ⟨q,hq,hne,he⟩ := root_germ L c g hg b hn hc hφ hi
  obtain ⟨hs,hc'⟩ := c.hyperplaneLine.c₁_germ hφ
  change -(4 * Real.pi)⁻¹ * levi (fun x =>
    coefficientLog L g b φ x + rootCorrection L c g b n (φ x)) z ![a,v] = _
  rw [Bochner.Line.Atlas.levi_root hq hne hs (n:ℝ)⁻¹ he,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_left_comm,h,hc' a v]

include hg hn hc in
theorem root_smooth :
    ContMDiff R 𝓘(ℝ,ℝ) ∞ (rootCorrection L c g b n) := by
  intro y
  let d := chartAt E y
  have hy : y ∈ d.source := mem_chart_source _ _
  have hx := d.map_source hy
  have hφ : ∀ᶠ z in 𝓝 (d y), MDifferentiableAt J J d.symm z :=
    (d.open_target.eventually_mem hx).mono fun _ hz =>
      (mdifferentiable_chart (I := J) y).symm.mdifferentiableAt hz
  have hi : Function.Injective (D E E d.symm (d y)) := by
    have eq : d ∘ d.symm =ᶠ[𝓝 (d y)] id :=
      (d.open_target.eventually_mem hx).mono fun _ hz => d.right_inv hz
    have he := mfderiv_comp (d y)
      ((mdifferentiable_chart (I := R) y).mdifferentiableAt (d.map_target hx))
      ((mdifferentiable_chart (I := R) y).symm.mdifferentiableAt hx)
    rw [eq.mfderiv_eq,mfderiv_id] at he
    exact Function.LeftInverse.injective (g := D E E d (d.symm (d y)))
      (fun v => DFunLike.congr_fun he.symm v)
  obtain ⟨q,hq,hne,he⟩ := root_germ L c g hg b hn hc hφ hi
  have hs := (c.hyperplaneLine.c₁_germ hφ).1
  have hq' : ContDiffAt ℝ ∞ (fun z => Real.log (‖q z‖ ^ 2)) (d y) :=
    ((hq.restrict_scalars ℝ).norm_sq ℂ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  have h₁ : ContDiffAt ℝ ∞ (rootCorrection L c g b n ∘ d.symm) (d y) := by
    refine (((hs.sub hq').const_smul (n:ℝ)⁻¹).sub
      (coefficientLog_smooth L g hg b hφ hi)).congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    exact eq_sub_of_add_eq' hz
  have hd : ContMDiffAt R R ∞ d y :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
  refine ((contMDiffAt_iff_contDiffAt.mpr h₁).comp y hd).congr_of_eventuallyEq ?_
  filter_upwards [d.open_source.eventually_mem hy] with p hp
  simp only [Function.comp_apply,d.left_inv hp]

end NonlinearBKNMorphism.ProjectiveMonodromy
