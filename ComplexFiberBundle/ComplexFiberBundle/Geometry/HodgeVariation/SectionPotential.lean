import ComplexFiberBundle.Geometry.HodgeVariation.HolLine
import ComplexFiberBundle.Geometry.HodgeVariation.LogNormPotential
import ComplexFiberBundle.Geometry.HodgeVariation.PotentialDerivatives

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
open DiskParametrix SurfaceMarking

set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

/-- The squared-norm convention ensures the coefficient of the local
logarithmic singularity is exactly the order of the section. -/
private theorem log_product {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.log (‖u * v‖ ^ 2) = Real.log (‖u‖ ^ 2) + Real.log (‖v‖ ^ 2) := by
  rw [norm_mul,mul_pow,Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]

private theorem log_power (u : ℂ) (n : ℤ) :
    Real.log (‖u ^ n‖ ^ 2) = (n:ℝ) * Real.log (‖u‖ ^ 2) := by
  rw [norm_zpow, ← Real.log_zpow]
  congr 1
  rw [← zpow_natCast,← zpow_mul,mul_comm n, zpow_mul,zpow_natCast]

private theorem unit_smooth {h : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ h a)
    (hn : h a ≠ 0) :
    ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ (fun w => Real.log (‖h w‖ ^ 2)) z := by
  filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn] with z hz hne
  have hd : ContDiffAt ℝ ∞ h z := hz.contDiffAt.restrict_scalars ℝ
  exact (hd.norm_sq ℝ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))

/-- Smoothness in the chart centered at each point gives smoothness on
a neighborhood in any one of those charts. -/
theorem smooth_on_chart (hX : ComplexAtlas X) {U : Set X} (ho : IsOpen U)
    {H : X → ℝ} (hs : ∀ x, x ∈ U →
      ContDiffAt ℝ ∞ (H ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) {x : X} (hx : x ∈ U) :
    ∀ᶠ z in 𝓝 (chartAt ℂ x x), ContDiffAt ℝ ∞ (H ∘ (chartAt ℂ x).symm) z := by
  let e := chartAt ℂ x
  have he : x ∈ e.source := mem_chart_source ℂ x
  have hm : U ∈ 𝓝 (e.symm (e x)) := by rw [e.left_inv he]; exact ho.mem_nhds hx
  filter_upwards [e.open_target.mem_nhds (e.map_source he),
    (e.continuousAt_symm (e.map_source he)).preimage_mem_nhds hm] with z hz hU
  let y := e.symm z
  let d := chartAt ℂ y
  have hy : y ∈ d.source := mem_chart_source ℂ y
  have ha : AnalyticAt ℂ (d ∘ e.symm) (e y) := hX x y y (e.map_target hz) hy
  rw [show e y = z from e.right_inv hz] at ha
  have h : ContDiffAt ℝ ∞ (d ∘ e.symm) z := ha.contDiffAt.restrict_scalars ℝ
  have hc := (hs y hU).comp z h
  apply hc.congr_of_eventuallyEq
  filter_upwards [(e.continuousAt_symm hz).preimage_mem_nhds
    (d.open_source.mem_nhds hy)] with w hw
  exact congrArg H (d.left_inv hw).symm

variable (B : HolLine X ι) (hX : ComplexAtlas X) (H : ι → X → ℝ)
  (hs : ∀ i x, x ∈ B.U i → ContDiffAt ℝ ∞ (H i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
  (hc : ∀ i j x, x ∈ B.U i → x ∈ B.U j → H j x = H i x + Real.log (‖B.g i j x‖ ^ 2))

include hX hs hc in
theorem metric_lap_eq (i j : ι) {x : X} (hi : x ∈ B.U i) (hj : x ∈ B.U j) :
    lap (H j ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
      lap (H i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  let e := chartAt ℂ x
  have he : x ∈ e.source := mem_chart_source ℂ x
  have hm : B.U i ∩ B.U j ∈ 𝓝 (e.symm (e x)) := by
    rw [e.left_inv he]
    exact ((B.op i).inter (B.op j)).mem_nhds ⟨hi,hj⟩
  let g := B.g i j ∘ e.symm
  have hg : AnalyticAt ℂ g (e x) := B.hol i j x hi hj
  have hn : g (e x) ≠ 0 := by
    unfold g
    rw [Function.comp_apply,e.left_inv he]
    exact B.nonzero i j x hi hj
  have h : H j ∘ e.symm =ᶠ[𝓝 (e x)]
      (fun z => H i (e.symm z) + Real.log (‖g z‖ ^ 2)) := by
    filter_upwards [(e.continuousAt_symm (e.map_source he)).preimage_mem_nhds hm] with z hz
    exact hc i j _ hz.1 hz.2
  exact (lap_congr h).trans ((lap_add (smooth_on_chart hX (B.op i) (hs i) hi)
    (unit_smooth hg hn)).trans (by rw [lap_log_norm_sq_of_analyticAt hg hn,add_zero]))

variable {n : X → ℤ} {f : ι → X → ℂ} (hf : B.Section n f)

/-- The arbitrary choice of local frame at each point makes a total
function. The value at a zero or pole does not enter the formula. -/
def sectionLog (B : HolLine X ι) (H : ι → X → ℝ) (f : ι → X → ℂ) (x : X) : ℝ :=
  H (B.cover x).choose x + Real.log (‖f (B.cover x).choose x‖ ^ 2)

include hc hf in
theorem sectionLog_eq (i : ι) {x : X} (hi : x ∈ B.U i) (hn : f i x ≠ 0) :
    sectionLog B H f x = H i x + Real.log (‖f i x‖ ^ 2) := by
  let j := (B.cover x).choose
  have hj : x ∈ B.U j := (B.cover x).choose_spec
  have h := hf.1 i j x hi hj
  have hne : f j x ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact hn h
  change H j x + Real.log (‖f j x‖ ^ 2) = _
  rw [hc i j x hi hj,h,log_product (B.nonzero _ _ _ hi hj) hne,add_assoc]

include hX hs hc hf in
/-- Poincaré–Lelong local decomposition of the logarithm of the
squared norm. This statement records both the regularity of the
remainder and its mixed derivative, in every frame. -/
theorem section_potential :
    ∃ (φ : X → ℝ) (ψ : X → ℂ → ℝ), ∀ x,
      let a := chartAt ℂ x x
      (∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ (ψ x) z) ∧
      (∀ᶠ z in 𝓝 a, z ≠ a ∨ n x = 0 →
        φ ((chartAt ℂ x).symm z) = ψ x z + (n x : ℝ) * Real.log (‖z - a‖ ^ 2)) ∧
      ∀ i, x ∈ B.U i → lap (ψ x) a = lap (H i ∘ (chartAt ℂ x).symm) a := by
  classical
  choose i hi using B.cover
  choose h hh hn he using fun x => hf.2 (i x) x (hi x)
  let ψ := fun (x : X) (z : ℂ) =>
    H (i x) ((chartAt ℂ x).symm z) + Real.log (‖h x z‖ ^ 2)
  refine ⟨sectionLog B H f,ψ,fun x => ?_⟩
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have ho : B.U (i x) ∈ 𝓝 (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact (B.op _).mem_nhds (hi x)
  have h₁ := smooth_on_chart hX (B.op (i x)) (hs (i x)) (hi x)
  have h₂ := unit_smooth (hh x) (hn x)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h₁,h₂] with z hz hu
    exact hz.add hu
  · filter_upwards [(e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds ho,
      (hh x).continuousAt.eventually_ne (hn x),he x] with z hz hu hv
    intro ha
    have hp : (z - e x) ^ n x ≠ 0 := by
      rcases ha with hne|hzero
      · exact zpow_ne_zero _ (sub_ne_zero.mpr hne)
      · rw [hzero,zpow_zero]
        exact one_ne_zero
    have hne : f (i x) (e.symm z) ≠ 0 := (hv ha).symm ▸ mul_ne_zero hp hu
    change sectionLog B H f (e.symm z) =
      H (i x) (e.symm z) + Real.log (‖h x z‖ ^ 2) + (n x : ℝ) * Real.log (‖z - e x‖ ^ 2)
    rw [sectionLog_eq B H hc hf (i x) hz hne]
    have hv' : f (i x) (e.symm z) = (z - e x) ^ n x * h x z := hv ha
    rw [hv',log_product hp hu,log_power]
    ring
  · intro j hj
    exact (lap_add h₁ h₂).trans (by
      rw [lap_log_norm_sq_of_analyticAt (hh x) (hn x),add_zero]
      exact metric_lap_eq B hX H hs hc j (i x) hj (hi x))

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
