import NonlinearBKNMorphism.Geometry.Correspondence.DensityRigidity
import NonlinearBKNMorphism.Geometry.Correspondence.MetricPolar

/-! # Hamiltonians and stabilizers for a positive anticanonical density -/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy RicciGenerator RicciVolume Coupling.Global
open scoped Manifold ContDiff
attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

universe u

section
variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)
    {g : SuspendedMetric.Tensor L.Y} (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    (w : L.Y.carrier → ℝ) (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
    (hwk : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : E ≃ₗ[ℂ] L.Y.model)

include hg hinv hwk in
theorem ratio_zero_density (a : L.G.Lie) (ha : L.G.Tangent m.group a.val)
    (t : ℝ) (y : L.Y.carrier) :
    ratio L a (density L g w b) (t : ℂ) y = 0 := by
  have h := L.G.real_exp_mem m.group m.compact a ha t
  have e : w (flow L a (t : ℂ) y) = w y := hwk ⟨_,h⟩ y
  have hz := ratio_zero_of_isometry L g hg b a (hinv h) y
  unfold ratio density
  rw [Pi.add_apply,Pi.add_apply,e]
  unfold ratio at hz
  linarith

local notation "V" => L.Y.model

include hw hwk in
theorem hasAction_of_density {l : ℝ} (hl : l ≠ 0)
    (ke : PositiveDensity L m.form w b l) : m.HasAction := by
  apply m.hasAction_of_component_directions
  intro a ha
  let c := (4 * Real.pi)⁻¹ / l
  let P := potential L a (density L m.form w b)
  have hr := m.ratio_zero_density m.kahler le_rfl w hwk b a ha
  have hp := potential_smooth L m.form m.kahler w b hw a hr
  refine ⟨fun x => c * P x,contMDiff_const.mul hp,fun y u => ?_⟩
  let M : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hm : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) M (P y) :=
    mdifferentiableAt_iff_differentiableAt.mpr M.differentiableAt
  have hd := mfderiv_comp y hm (hp.mdifferentiable (by simp) y)
  rw [mfderiv_eq_fderiv,M.hasFDerivAt.fderiv] at hd
  refine (DFunLike.congr_fun hd u).trans ?_
  change c * D V ℝ P y u = _
  have he := potential_density_equation L m.form m.kahler w b hw a hr ke y u
  unfold c P
  rw [div_mul_eq_mul_div,div_eq_iff hl]
  rw [neg_mul] at he
  linear_combination -he

end

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)
    [CompactSpace L.Y.carrier]
    {g : SuspendedMetric.Tensor L.Y} (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    (w : L.Y.carrier → ℝ) (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
    (hwk : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : E ≃ₗ[ℂ] L.Y.model) {l : ℝ} (hl : 0 < l) (ke : PositiveDensity L g w b l)

include hg hinv hw hwk hl ke in
theorem stabilizer_of_density : stabilizer L g = m.group := by
  apply le_antisymm _ hinv
  intro a ha
  obtain ⟨v,hv,k,rfl⟩ := m.polar a
  have hi : L.G.param 1 (Complex.I • v) ∈ stabilizer L g := by
    have h := (stabilizer L g).mul_mem ha ((stabilizer L g).inv_mem (hinv k.property))
    rwa [mul_inv_cancel_right] at h
  have hf (y : L.Y.carrier) : flow L v Complex.I y = y :=
    density_fixed L g hg w b hw v hl ke (m.ratio_zero_density hg hinv w hwk b v hv)
      (ratio_zero_of_isometry L g hg b v hi) y Complex.I
  refine m.group.mul_mem ?_ k.property
  change L.G.param 1 (Complex.I • v) ∈ (stabilizer L m.form : Set L.G.Points)
  rw [sameStabilizer]
  intro y u v'
  change m.form.eval (flow L v Complex.I y,SuspendedMetric.jac L.Y (flow L v Complex.I) y u,
    SuspendedMetric.jac L.Y (flow L v Complex.I) y v') = _
  have he : flow L v Complex.I = id := funext hf
  rw [he,SuspendedMetric.jac_id]
  rfl

/-- The new model with the given invariant curvature form. -/
def fromDensity (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    (w : L.Y.carrier → ℝ) (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
    (hwk : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y)
    (b : E ≃ₗ[ℂ] L.Y.model) {l : ℝ} (hl : 0 < l)
    (ke : PositiveDensity L g w b l) : MatrixMetric L where
  form := g
  kahler := hg
  compact := by
    rw [m.stabilizer_of_density hg hinv w hw hwk b hl ke]
    exact m.compact

theorem fromDensity_invariant (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    (w : L.Y.carrier → ℝ) (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
    (hwk : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y)
    (b : E ≃ₗ[ℂ] L.Y.model) {l : ℝ} (hl : 0 < l)
    (ke : PositiveDensity L g w b l) :
    ∀ k : (m.fromDensity hg hinv w hw hwk b hl ke).group, ∀ y, w (L.act k.val y) = w y := by
  intro k y
  have h : k.val ∈ m.group := by
    rw [← m.stabilizer_of_density hg hinv w hw hwk b hl ke]
    exact k.property
  exact hwk ⟨_,h⟩ y

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
