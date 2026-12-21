import NonlinearBKNMorphism.Geometry.Correspondence.RicciVolume

/-!
# Hamiltonian action from an Einstein tensor

The derivative of the log volume in imaginary time gives the scalar
Hamiltonian for each infinitesimal isometry. No projectivity assumption enters
this argument. Nonzero Einstein constant is sufficient.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy RicciGenerator HarmonicMetric.DetMetric Coupling.Global Subfibrations
open Filter
open scoped Manifold ContDiff Topology
open private back_center from NonlinearBKNMorphism.Geometry.Correspondence.MomentChart

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 900000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (g : SuspendedMetric.Tensor L.Y) (m : SuspendedMetric.Kahler L.Y g)
  (hk : L.G.CompactRealForm (stabilizer L g))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃ₗ[ℂ] L.Y.model)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "R" => 𝓘(ℝ,V)

/-- The Einstein condition in an auxiliary linear frame. The atlas
itself can be modeled on a normed space without a Hilbert norm. -/
def EinsteinFrame (l : ℝ) : Prop :=
  ∀ (φ : V → Y) (z : V), (∀ᶠ w in 𝓝 z, MDifferentiableAt J J φ w) →
    Function.Injective (D V V φ z) →
    ∀ a w : V, -(4 * Real.pi)⁻¹ * levi
      (fun x => Real.log (weight (fun u v => g.eval (φ x,
        D V V φ x (b u),D V V φ x (b v))))) z ![a,w] =
          l * (g.eval (φ z,D V V φ z a,D V V φ z w)).im

variable (v : L.G.Lie) (hv : L.G.Tangent (stabilizer L g) v.val)
local notation "U" => potential L v (logVolume L g b)

include m hk hv in
theorem smooth_potential : ContMDiff R 𝓘(ℝ,ℝ) ∞ U := by
  intro y
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source V y
  have hs : ContDiffAt ℝ ∞ (U ∘ e.symm) (e y) :=
    (potential_chart L v (logVolume L g b) y (e.map_source hy)
      (fun _ hx => localDensity_smooth L g m b y hx) (real_ratio_zero L g m b hk v hv)).1
  have ht : ContMDiffAt R 𝓘(ℝ,ℝ) ∞ (U ∘ e.symm) (e y) := contMDiffAt_iff_contDiffAt.mpr hs
  have hc : ContMDiffAt R R ∞ e y :=
    (contMDiffOn_chart (I := R) (n := ∞) (x := y)).contMDiffAt (e.open_source.mem_nhds hy)
  apply (ht.comp y hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with p hp using congrArg U (e.left_inv hp).symm

include m hk hv in
theorem potential_equation (l : ℝ) (ke : EinsteinFrame L g b l) (y : Y) (w : V) :
    -(4 * Real.pi)⁻¹ * D V ℝ U y w =
      l * (g.eval (y,field L v y (chartAt V y y),w)).im := by
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source V y
  have hx := e.map_source hy
  have he (u : V) : D V V e.symm (e y) u = u := back_center L y u
  have hc := (mdifferentiable_chart (I := R) y).symm.mdifferentiableAt hx
  have hd := mfderiv_comp (e y) ((smooth_potential L g m hk b v hv).mdifferentiable (by simp) _) hc
  rw [mfderiv_eq_fderiv] at hd
  have de : fderiv ℝ (U ∘ e.symm) (e y) w = D V ℝ U y w := by
    refine (DFunLike.congr_fun hd w).trans ?_
    change D V ℝ U (e.symm (e y)) (D V V e.symm (e y) w) = _
    rw [he,e.left_inv hy]
  have hm : ∀ᶠ z in 𝓝 (e y), MDifferentiableAt J J e.symm z := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
      using (mdifferentiable_chart (I := J) y).symm.mdifferentiableAt hz
  have hi : Function.Injective (D V V e.symm (e y)) := by
    intro a c h
    rwa [he,he] at h
  have hq := ke e.symm (e y) hm hi (field L v y (e y)) w
  rw [he,he,e.left_inv hy] at hq
  have hgerm : localDensity L (logVolume L g b) y =ᶠ[𝓝 (e y)] fun x =>
      Real.log (weight (fun a c => g.eval (e.symm x,
        D V V e.symm x (b a),D V V e.symm x (b c)))) := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz using logVolume_chart L g m b y hz
  have ht := (potential_chart L v (logVolume L g b) y hx
    (fun _ hz => localDensity_smooth L g m b y hz) (real_ratio_zero L g m b hk v hv)).2 w
  rw [← de,ht,levi_congr hgerm]
  exact hq

include m hk in
theorem hamiltonian_directions (l : ℝ) (hl : l ≠ 0) (ke : EinsteinFrame L g b l) :
    ∀ a : L.G.Lie, L.G.Tangent (stabilizer L g) a.val →
      ∃ f : Y → ℝ, ContMDiff R 𝓘(ℝ,ℝ) ∞ f ∧ ∀ y w,
        D V ℝ f y w = -(g.eval (y,field L a y (chartAt V y y),w)).im := by
  intro a ha
  let c := (4 * Real.pi)⁻¹ / l
  let P := potential L a (logVolume L g b)
  have hp := smooth_potential L g m hk b a ha
  refine ⟨fun x => c * P x,contMDiff_const.mul hp,fun y w => ?_⟩
  let M : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hm : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) M (P y) :=
    mdifferentiableAt_iff_differentiableAt.mpr M.differentiableAt
  have hd := mfderiv_comp y hm (hp.mdifferentiable (by simp) y)
  rw [mfderiv_eq_fderiv,M.hasFDerivAt.fderiv] at hd
  refine (DFunLike.congr_fun hd w).trans ?_
  change c * D V ℝ P y w = _
  have he := potential_equation L g m hk b a ha l ke y w
  unfold c P
  rw [div_mul_eq_mul_div,div_eq_iff hl]
  rw [neg_mul] at he
  linear_combination -he

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
