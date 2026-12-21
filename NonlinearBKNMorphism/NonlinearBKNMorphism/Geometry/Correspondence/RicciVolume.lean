import NonlinearBKNMorphism.Geometry.Correspondence.RicciFlow
import NonlinearBKNMorphism.Geometry.Correspondence.PathReduction

/-!
# The determinant density of a suspended Kähler tensor

A linear frame transports tangent vectors from an auxiliary Hermitian
space. This choice permits arbitrary norms on the complex atlas of Y.
The density in a holomorphic chart is computed from the Hermitian
coefficients in that chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy RicciGenerator HarmonicMetric.DetMetric Coupling.Global
open Filter
open scoped Manifold ContDiff Topology
open SuspendedMetric.Kahler
open private real_derivative from NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 700000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (g : SuspendedMetric.Tensor L.Y) (m : SuspendedMetric.Kahler L.Y g)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃ₗ[ℂ] L.Y.model)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)

private def inFrame (y : Y) : Form E where
  form := LinearMap.mk₂ ℝ (fun a w => g.eval (y,b a,b w))
    (by
      intro a w u
      rw [map_add]
      exact LinearMap.congr_fun ((m.metric y).form.map_add (b a) (b w)) (b u))
    (by
      intro c a w
      rw [show b (c • a) = c • b a from (b.restrictScalars ℝ).map_smul c a]
      exact LinearMap.congr_fun ((m.metric y).form.map_smul c (b a)) (b w))
    (by
      intro a w u
      rw [map_add,m.add])
    (by
      intro c a w
      rw [show b (c • w) = c • b w from (b.restrictScalars ℝ).map_smul c w]
      exact ((m.metric y).form (b a)).map_smul c (b w))
  linear_I a w := by
    change g.eval (y,b a,b (Complex.I • w)) = Complex.I * g.eval (y,b a,b w)
    rw [map_smul, m.smul]
  symm a w := m.hermitian y (b a) (b w)
  pos a ha := m.positive y (b a) ((map_ne_zero_iff b b.injective).mpr ha)

def logVolume (y : Y) := Real.log (weight (fun a w => g.eval (y,b a,b w)))

include m in
theorem logVolume_pull (y : Y) {A : V →L[ℂ] V} (ha : Function.Injective A) :
    Real.log (weight (fun a w => g.eval (y,A (b a),A (b w)))) =
        logVolume L g b y + logJac A ∧
      0 < weight (fun a w => g.eval (y,A (b a),A (b w))) := by
  let B := (b.symm.toLinearMap.comp (A.toLinearMap.comp b.toLinearMap)).toContinuousLinearMap
  have hi : Function.Injective B := b.symm.injective.comp (ha.comp b.injective)
  have hm (a : E) : b (B a) = A (b a) := b.apply_symm_apply _
  have eq : (fun a w => (inFrame L g m b y).form (B a) (B w)) =
      (fun a w => g.eval (y,A (b a),A (b w))) := by
    funext a w
    change g.eval (y,b (B a),b (B w)) = _
    rw [hm,hm]
  have hd : LinearMap.det B.toLinearMap = LinearMap.det A.toLinearMap :=
    LinearMap.det_conj A.toLinearMap b.symm
  have he : logJac B = logJac A := by rw [logJac,hd,logJac]
  rw [← eq,log_weight (inFrame L g m b y) hi,he]
  exact ⟨rfl,pull_weight_pos _ hi⟩

include m in
theorem real_ratio_zero (hk : L.G.CompactRealForm (stabilizer L g)) (v : L.G.Lie) (hv : L.G.Tangent (stabilizer L g) v.val) (t : ℝ) (y : Y) :
    ratio L v (logVolume L g b) (t : ℂ) y = 0 := by
  have h : L.G.param 1 ((t : ℂ) • v) ∈ metricStabilizer L.G L.Y L.action g := by
    rw [← sameStabilizer]
    exact L.G.real_exp_mem (stabilizer L g) hk v hv t
  unfold ratio
  rw [← (logVolume_pull L g m b _ (flow_injective L v (t : ℂ) y)).1]
  apply sub_eq_zero.mpr
  apply congrArg (Real.log ∘ weight)
  exact funext (fun a => funext fun w => h y (b a) (b w))

variable (p : L.Y.carrier)
local notation "e" => chartAt V p

include m in
theorem logVolume_chart {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) :
    localDensity L (logVolume L g b) p x =
      Real.log (weight (fun a w => g.eval ((e).symm x,
        D V V (e).symm x (b a),D V V (e).symm x (b w)))) := by
  have hc := (mdifferentiable_chart (I := J) p).symm.mdifferentiableAt hx
  have hr := (mdifferentiable_chart (I := 𝓘(ℝ,V)) p).symm.mdifferentiableAt hx
  have he (a : V) : D V V (e).symm x a = frame L p x a := real_derivative hc hr a
  simp_rw [he]
  exact (logVolume_pull L g m b _ (frame_injective L p hx)).1.symm

include m in
theorem localDensity_smooth {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) :
    ContDiffAt ℝ ∞ (localDensity L (logVolume L g b) p) x := by
  let F := fun (z : V) (a w : E) => g.eval ((e).symm z,frame L p z (b a),frame L p z (b w))
  have he : localDensity L (logVolume L g b) p =ᶠ[𝓝 x] fun z => Real.log (weight (F z)) := by
    filter_upwards [(e).open_target.mem_nhds hx] with z hz
      using (logVolume_pull L g m b _ (frame_injective L p hz)).1.symm
  have hs : ContDiffAt ℝ ∞ (fun z => weight (F z)) x := by
    apply weight_smooth
    intro a w
    exact (m.smooth (e).open_target (e).symm
      (mdifferentiable_chart (I := J) p).symm.1 (b a) (b w)).contDiffAt
      ((e).open_target.mem_nhds hx)
  have hp : 0 < weight (F x) := (logVolume_pull L g m b _ (frame_injective L p hx)).2
  exact (hs.log hp.ne').congr_of_eventuallyEq he

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
