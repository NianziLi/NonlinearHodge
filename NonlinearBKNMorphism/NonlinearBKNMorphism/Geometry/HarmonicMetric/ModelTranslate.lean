import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelDeterminant

/-!
# Translating the metric by a holomorphic isometry

In a holomorphic chart the error from translating the volume density
is the logarithm of a squared holomorphic Jacobian. Consequently each
translated correction gives the same prescribed curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations Coupling.Global Bochner HarmonicMetric.DetMetric RicciGenerator
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] (Ω : TwoForm E Y)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

local notation "C" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)

open private tangentHermitian from NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
open private metric from NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelDeterminant
open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections
open private smooth_det from NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalJacobian

variable (a : Y → Y) (ha : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) a)
    (hi : ∀ y v w, val Ω (a y) ![D E E a y v,D E E a y w] = val Ω y ![v,w])

private def actionD (y : Y) : E →L[ℂ] E := mfderiv C C a y

include hΩ ha hi in
private theorem volume_change (y : Y) :
    Function.Injective (actionD (E := E) a y) ∧
    logVolume Ω y = logVolume Ω (a y) + logJac (actionD (E := E) a y) := by
  have e (v w : E) : pair Ω (a y) (actionD (E := E) a y v) (actionD (E := E) a y w) = pair Ω y v w := by
    have hd (v : E) : D E E a y v = actionD (E := E) a y v := underlyingDerivative (ha y) v
    have hv := hi y
    simp_rw [hd] at hv
    apply Complex.ext
    · exact (congrArg (fun t => val Ω (a y) ![actionD (E := E) a y v,t])
        ((actionD (E := E) a y).map_smul Complex.I w).symm).trans (hv v _)
    · exact hv v w
  have eq (v w : E) : (tangentHermitian Ω hΩ (a y)).form (actionD (E := E) a y v) (actionD (E := E) a y w) =
      (tangentHermitian Ω hΩ y).form v w := by rw [metric,metric,e]
  have hinj : Function.Injective (actionD (E := E) a y) := by
    intro v u hu
    apply sub_eq_zero.mp
    by_contra h
    have hp := (tangentHermitian Ω hΩ y).pos (v-u) h
    rw [← eq,map_sub,hu,sub_self] at hp
    simp at hp
  have hv := log_weight (tangentHermitian Ω hΩ (a y)) hinj
  simp_rw [eq,metric Ω hΩ] at hv
  exact ⟨hinj,hv⟩

private def localAction (y : Y) : E → E :=
  (chartAt E (a y)) ∘ a ∘ (chartAt E y).symm

include hΩ ha hi in
private theorem chart_volume (y : Y) (z : E)
    (hz : z ∈ (chartAt E y).target)
    (hy : a ((chartAt E y).symm z) ∈ (chartAt E (a y)).source) :
    Function.Injective (fderiv ℂ (localAction (E := E) a y) z) ∧
    logDensity Ω y z = logDensity Ω (a y) (localAction (E := E) a y z) +
      logJac (fderiv ℂ (localAction (E := E) a y) z) := by
  let c := chartAt E y
  let d := chartAt E (a y)
  let g := localAction (E := E) a y
  have hg : g z ∈ d.target := d.map_source hy
  have h₁ := (mdifferentiable_chart (I := C) y).symm.mdifferentiableAt hz
  have h₂ := ha (c.symm z)
  have h₃ := (mdifferentiable_chart (I := C) (a y)).mdifferentiableAt hy
  have h₄ := (mdifferentiable_chart (I := C) (a y)).symm.mdifferentiableAt hg
  have hd : MDifferentiableAt C C g z := h₃.comp z (h₂.comp z h₁)
  have he : d.symm ∘ g =ᶠ[𝓝 z] a ∘ c.symm := by
    filter_upwards [(h₂.comp z h₁).continuousAt.eventually (d.open_source.eventually_mem hy)]
      with u hu using d.left_inv hu
  let J := coordinateD c.symm z
  let M := coordinateD d.symm (g z)
  let N := actionD (E := E) a (c.symm z)
  let U := fderiv ℂ g z
  have eq : M.comp U = N.comp J := by
    have h := mfderiv_comp z h₄ hd
    rw [he.mfderiv_eq,mfderiv_comp z h₂ h₁,mfderiv_eq_fderiv] at h
    exact h.symm
  have hJ := chart_injective y hz
  have hM := chart_injective (a y) hg
  obtain ⟨hN,hn⟩ := volume_change Ω hΩ a ha hi (c.symm z)
  have hU : Function.Injective U := by
    intro v w h
    apply hJ
    apply hN
    change N.comp J v = N.comp J w
    rw [← eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h]
  have huv : logJac M + logJac U = logJac N + logJac J := by
    rw [← logJac_comp hM hU,← logJac_comp hN hJ,eq]
  refine ⟨hU,?_⟩
  change logDensity Ω y z = logDensity Ω (a y) (g z) + logJac U
  have hx : d.symm (g z) = a (c.symm z) := d.left_inv hy
  rw [(model_weight Ω hΩ y hz).1,(model_weight Ω hΩ (a y) hg).1,hx,hn]
  change (_ + logJac N) + logJac J = (_ + logJac M) + logJac U
  rw [add_assoc,add_assoc,huv]

variable (H : Bochner.Line.Atlas E Y) {n : ℕ} (hn : 0 < n)
    (hA : Anticanonical H n) (hcurv : H.c₁ = Ω)

include hΩ ha hi hn hA hcurv in
theorem translated_class : ModelClass Ω (correction Ω H n ∘ a) n := by
  let _ := complexAtlasSmooth E Y
  intro y v w
  let c := chartAt E y
  let d := chartAt E (a y)
  let z := c y
  let φ := a ∘ c.symm
  let g := localAction (E := E) a y
  have hy : y ∈ c.source := mem_chart_source E y
  have hz : z ∈ c.target := c.map_source hy
  have hx : φ z = a y := congrArg a (c.left_inv hy)
  have h₁ : ContMDiffAt C C ∞ c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have hφ : ContMDiffAt C C ∞ φ z := (holomorphic_smooth ha _).comp z h₁
  have hd : φ z ∈ d.source := hx.symm ▸ mem_chart_source E (a y)
  have hg : ContDiffAt ℂ ∞ g z := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)).comp z hφ)
  let Δ := fun t => LinearMap.det (fderiv ℂ g t).toLinearMap
  have hd' : ContDiffAt ℂ ∞ Δ z :=
    smooth_det fun b => (hg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := b))
  have hne : Δ z ≠ 0 := det_ne_zero (chart_volume Ω hΩ a ha hi y z hz hd).1
  let q := fun t => ((Δ t)⁻¹)^n
  have hq : ContDiffAt ℂ ∞ q z := (hd'.inv hne).pow n
  have hq' : q z ≠ 0 := pow_ne_zero _ (inv_ne_zero hne)
  let m := modelLog (correction Ω H n ∘ a) y Ω
  have hm : ∀ᶠ t in 𝓝 z, m t = (n : ℝ)⁻¹ *
      (H.logWeight (φ z) (φ t) - Real.log (‖q t‖ ^ 2)) := by
    filter_upwards [c.open_target.eventually_mem hz,
      hφ.continuousAt.eventually (d.open_source.eventually_mem hd),
      hφ.continuousAt.eventually ((H.opened _).eventually_mem (H.center (φ z)))] with t ht ht' ht''
    have hv := (chart_volume Ω hΩ a ha hi y t ht ht').2
    have hh : d.symm (g t) = φ t := d.left_inv ht'
    have he : d.symm (g t) ∈ H.U (a y) := by rw [hh,← hx]; exact ht''
    have h := model_read Ω hΩ (a y) (d.map_source ht') H hn hA he
    have eq : logDensity Ω (a y) (g t) + correction Ω H n (φ t) =
        (n : ℝ)⁻¹ * H.logWeight (a y) (φ t) := by
      rw [← hh]
      simpa only [logDensity,modelLog,add_zero] using! h
    have e : m t = logDensity Ω y t + correction Ω H n (φ t) := by
      simp only [m,modelLog,logDensity,add_zero,Function.comp_apply,φ,c]
    have hq₁ : Real.log (‖q t‖ ^ 2) = -((n:ℝ) * logJac (fderiv ℂ g t)) := by
      rw [show q t = ((Δ t)⁻¹)^n from rfl, norm_pow, norm_inv,← pow_mul,mul_comm n,pow_mul,Real.log_pow,
        inv_pow,Real.log_inv,mul_neg]
      rfl
    rw [e,hv,add_right_comm,eq,hq₁,hx]
    have hnn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  obtain ⟨hs,hc⟩ := pull_germ H hφ
  have hder (u : E) : D E E φ z u = D E E a y u := by
    have h₀ : D E E c.symm z u = u := by
      simpa only [Line.Atlas.chart_center] using Line.Atlas.chart_inverse y y hy u
    have h' := mfderiv_comp z (((smooth_of_complex (holomorphic_smooth ha)) _).mdifferentiableAt
      (by simp)) ((smoothAt_of_complex h₁).mdifferentiableAt (by simp))
    refine (DFunLike.congr_fun h' u).trans ?_
    change D E E a (c.symm (c y)) (D E E c.symm z u) = _
    rw [h₀,c.left_inv hy]
  have h₀ := hc v w
  rw [hder,hder,hcurv,hx,hi] at h₀
  change _ * (_ * levi m z ![v,w]) = _
  rw [Line.Atlas.levi_root hq hq' hs (n:ℝ)⁻¹ hm,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,mul_left_comm (-(4 * Real.pi)⁻¹),hx,h₀,← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hn.ne'),one_mul]

end NonlinearBKNMorphism.Polarized.Principal
