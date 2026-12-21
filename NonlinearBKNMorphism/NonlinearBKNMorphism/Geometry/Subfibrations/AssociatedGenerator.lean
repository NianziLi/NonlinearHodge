import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexStabilizer
import NonlinearBKNMorphism.Geometry.AssociatedBundles.CurvatureActionCharts

/-!
# Orbit generators in associated-bundle coordinates

The coordinate coefficient of the associated connection uses the
negative differential of the positive orbit. The stabilizer theorem
uses the differential of the inverse orbit. We identify these directly
by time reversal of the exponential curve at zero.
-/

noncomputable section
open Set Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Coupling.Associated

namespace NonlinearBKNMorphism.Subfibrations.Associated
universe u

variable {G Y : ComplexManifold.{u}}
    [Group G.carrier] [MulAction G.carrier Y.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    (ha : HolomorphicAction G Y)

local notation "RG" => 𝓘(ℝ,G.model)
local notation "RY" => 𝓘(ℝ,Y.model)
local notation "CG" => 𝓘(ℂ,G.model)
local notation "CY" => 𝓘(ℂ,Y.model)
local notation "R" => 𝓘(ℝ,ℝ)

include ha


theorem inverse_orbit_neg (y : Y.carrier) (a : G.model) :
    fundamental G.carrier G.model Y.model y a =
      -(show Y.model from mfderiv CG CY (fun g : G.carrier => g • y) 1 a) := by
  let _ := ActionFlow.realLie (L := G.model) (G := G.carrier)
  let _ := realAtlasOfComplex Y.model Y.carrier
  let _ := smooth_action_of_holomorphic ha
  let q := ActionFlow.exponential G.carrier a
  let p := fun g : G.carrier => g • y
  have hp : MDifferentiable CG CY p := ha.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hr := (smooth_of_complex (holomorphic_smooth hp)).mdifferentiable (by simp)
  have hn : HasMFDerivAt R R (fun t : ℝ => -t) 0 (-ContinuousLinearMap.id ℝ ℝ) :=
    (hasFDerivAt_id (𝕜 := ℝ) 0).neg.hasMFDerivAt
  have ht : HasMFDerivAt R RG q.path (-0)
      (ContinuousLinearMap.toSpanSingleton ℝ a) := by
    rw [neg_zero]
    exact q.velocity
  have hd : HasMFDerivAt RG RY p (q.path (-0)) (mfderiv RG RY p 1) := by
    rw [neg_zero,q.zero]
    exact (hr _).hasMFDerivAt
  have he : (fun t => q.flow t y) =ᶠ[𝓝 0] p ∘ q.path ∘ (fun t => -t) := by
    filter_upwards with t
    have h : q.path t * q.path (-t) = 1 := by rw [← q.add,add_neg_cancel,q.zero]
    exact congrArg p (inv_eq_of_mul_eq_one_right h)
  have hm := (hd.comp (f := q.path ∘ (fun t : ℝ => -t)) 0 (ht.comp 0 hn)).congr_of_eventuallyEq he
  have h := DFunLike.congr_fun
    ((q.isIntegralCurve (E := Y.model) y 0).mfderiv.symm.trans hm.mfderiv) (1 : ℝ)
  change (1 : ℝ) • fundamental G.carrier G.model Y.model (q.flow 0 y) a =
    mfderiv RG RY p 1 ((-1 : ℝ) • a) at h
  rw [one_smul,q.flow_zero,neg_one_smul] at h
  let d : G.model →L[ℝ] Y.model := mfderiv RG RY p 1
  exact h.trans ((map_neg d a).trans (congrArg (fun v : Y.model => -v)
    (real_mfderiv_complex (hp 1) (hr 1) a)))

open NonlinearHodge.PaperGeometry.AssociatedHiggs

set_option maxHeartbeats 1200000 in
omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] in
theorem tau_center (y : Y.carrier) (a : G.model) :
    tau (localAction G Y y) 0 a = -(show Y.model from mfderiv CG CY (fun g : G.carrier => g • y) 1 a) := by
  let p := fun g : G.carrier => g • y
  let e := chartAt G.model (1 : G.carrier)
  let d := chartAt Y.model y
  let F := d ∘ p ∘ e.symm
  have hp : MDifferentiable CG CY p := ha.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hy : p 1 = y := one_smul G.carrier y
  have h : DifferentiableWithinAt ℂ (chartAt Y.model (p 1) ∘ p ∘ e.symm)
      (Set.range (id : G.model → G.model)) (e 1) :=
    (hp 1).differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id,differentiableWithinAt_univ,hy] at h
  have hF : DifferentiableAt ℂ F (e 1) := h
  have he (b : G.model) : mfderiv CG CY p 1 b = fderiv ℂ F (e 1) b := by
    unfold mfderiv
    rw [ite_eq_left (hp 1)]
    change fderivWithin ℂ (chartAt Y.model (p 1) ∘ p ∘ e.symm)
      (Set.range (id : G.model → G.model)) (e 1) b = _
    rw [Set.range_id,fderivWithin_univ,hy]
  have h₁ : HasFDerivAt F (fderiv ℂ F (e 1)) ((0 : G.model) + e 1) := by
    rw [zero_add]
    exact hF.hasFDerivAt
  have hg := (h₁.comp 0 ((hasFDerivAt_id (𝕜 := ℂ) 0).add_const (e 1))).sub_const (d y)
  have hd : HasFDerivAt (fun z => localAction G Y y (z,0)) (fderiv ℂ F (e 1)) 0 := by
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards with z
    change encode Y y (decode G 1 z • decode Y y 0) = _
    rw [decode_zero]
    rfl
  rw [← negative_slice _ _ _ (actionNear G Y ha y 0 (zero_mem_centeredTarget Y y)).self_of_nhds,
    hd.fderiv,map_neg]
  exact congrArg Neg.neg (he a).symm

theorem tau_inverseGenerator (y : Y.carrier) (a : G.model) :
    tau (localAction G Y y) 0 a = inverseGenerator G.carrier G.model Y.model a y := by
  rw [← real_inverseGenerator ha,inverse_orbit_neg ha,tau_center ha]

end NonlinearBKNMorphism.Subfibrations.Associated
