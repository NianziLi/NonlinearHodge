import ComplexFiberBundle.Geometry.HodgeVariation.SliceMarkMotion

noncomputable section
open Complex Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U X ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace X] {j : CurveAtlas X ι}

/-- The two summands of the first variation of an evaluation along a moving argument. -/
theorem splitting_rate {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : U × Z → ℂ) {γ : ℝ → U} {a : U} (h₀ : γ 0 = 0) (h : HasDerivAt γ a 0)
    {B : ℝ → Z} {b z : Z} (hb₀ : B 0 = z) (hb : HasDerivAt B b 0)
    (hf : DifferentiableAt ℝ F (0,z)) {v w : ℂ}
    (hv : HasDerivAt (fun t => F (γ t,z)) v 0)
    (hw : HasDerivAt (fun t => F (0,B t)) w 0) :
    HasDerivAt (fun t => F (γ t,B t)) (v+w) 0 := by
  let D := fderiv ℝ F (0,z)
  have he {p : ℝ → U} {q : ℝ → Z} {x : U} {y : Z}
      (hp : HasDerivAt p x 0) (hq : HasDerivAt q y 0) (hp₀ : p 0 = 0) (hq₀ : q 0 = z) :
      HasDerivAt (fun t => F (p t,q t)) (D (x,y)) 0 := by
    have hd : HasFDerivAt F D (p 0,q 0) := by rw [hp₀,hq₀]; exact hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 (hp.prodMk hq)
  rw [hv.unique (he h (hasDerivAt_const _ z) h₀ rfl),
      hw.unique (he (hasDerivAt_const _ _) hb rfl hb₀),← map_add]
  simpa using he h hb h₀ hb₀

namespace SliceMotion

variable (M : SliceMotion j U) {i : ι} {z : ℂ}
  {γ : ℝ → U} {a : U} (h₀ : γ 0 = 0) (h : HasDerivAt γ a 0)

include h₀ h in
theorem motion_derivative (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t => M.localMap i (γ t,z)) ((M.velocity a).v i z) 0 := by
  have hf : DifferentiableAt ℝ (M.localMap i) (0,z) :=
    (M.sm i z hz).differentiableAt (by simp)
  have hd := hf.hasFDerivAt
  have hd' : HasFDerivAt (M.localMap i) (fderiv ℝ (M.localMap i) (0,z)) (γ 0,z) :=
    by rw [h₀]; exact hd
  exact hd'.comp_hasDerivAt (0:ℝ) (h.prodMk (hasDerivAt_const 0 z))

include h₀ h in
theorem mark_rate (hz : z ∈ (j.e i).target) (F : U × ℂ × ℂ → ℂ)
    (hf : DifferentiableAt ℝ F (0,z,1))
    {v : ℂ} (hv : HasDerivAt (fun t => F (γ t,z,1)) v 0)
    (c : ℂ → ℂ) (hc : DifferentiableAt ℂ c z)
    (hbase : ∀ y ∈ (j.e i).target, ∀ d, F (0,y,d) = d * c y) :
    HasDerivAt (fun t => F (γ t,M.localMap i (γ t,z),M.spatial i (γ t,z) 1))
      (v + fderiv ℝ (fun x => (M.velocity a).v i x * c x) z 1) 0 := by
  have hb := M.motion_derivative h₀ h hz
  have hd := M.spatial_derivative i z hz 1 h₀ h
  refine splitting_rate F h₀ h (B := fun t =>
    (M.localMap i (γ t,z),M.spatial i (γ t,z) 1)) ?_ (hb.prodMk hd) hf hv ?_
  · rw [h₀,M.base i z hz,M.spatial_base i z hz]
  have hv' : DifferentiableAt ℝ ((M.velocity a).v i) z :=
    ((M.velocity a).smooth i z hz).differentiableAt (by simp)
  have h₁ : M.localMap i (γ 0,z) = z := by rw [h₀,M.base i z hz]
  have hh : HasDerivAt c (deriv c z) (M.localMap i (γ 0,z)) := by rw [h₁]; exact hc.hasDerivAt
  have ht := (hh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hb
  have hs := hd.mul ht
  have hm : HasDerivAt (fun t =>
      M.spatial i (γ t,z) 1 * c (M.localMap i (γ t,z)))
      (fderiv ℝ (fun x => (M.velocity a).v i x * c x) z 1) 0 := by
    apply hs.congr_deriv
    rw [Function.comp_apply,h₁,h₀,M.spatial_base i z hz,fderiv_fun_mul hv' (hc.restrictScalars ℝ),
      (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [smul_eq_mul]
    ring
  apply hm.congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.eventually ((j.e i).open_target.eventually_mem
    (show M.localMap i (γ 0,z) ∈ _ by rw [h₁]; exact hz))] with t ht'
  exact hbase _ ht' _

end SliceMotion

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end
