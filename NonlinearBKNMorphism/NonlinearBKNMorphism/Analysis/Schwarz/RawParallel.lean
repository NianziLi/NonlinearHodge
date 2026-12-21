import NonlinearBKNMorphism.Analysis.ChernLu.NormalRaw

/-!
# The chart metric on its entire coordinate domain

The normal chart in the curvature estimates uses a pointwise unitary identification.
The metric, though defined using these identifications, is smooth at every point of
the chart by polarization of the squared lengths given by the smooth two-form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Schwarz

open ChernLu.Normal Complex Filter Bochner Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

section Charts

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

theorem rawMetric_isUnit (s : S) {z : Model B}
    (hz : (unitary Ω hΩ s).symm z ∈ (chartAt B s).target) :
    IsUnit (rawMetric Ω hΩ s z) := by
  let c := chartAt B s
  let U := unitary Ω hΩ s
  let t := c.symm (U.symm z)
  have ht : t ∈ c.source := c.map_target hz
  have he : position Ω hΩ s t = z := by
    change U (c (c.symm _)) = z
    rw [c.right_inv hz, U.apply_symm_apply]
  have hs : Function.Surjective (rawMap Ω hΩ s z) := by
    intro v
    obtain ⟨w,rfl⟩ := (unitary Ω hΩ t).surjective v
    refine ⟨U (chartD s t w), ?_⟩
    exact he ▸ rawMap_apply Ω hΩ s t ht w
  have h : IsUnit (rawMap Ω hΩ s z) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨(LinearMap.injective_iff_surjective (f := (rawMap Ω hΩ s z).toLinearMap)).mpr hs, hs⟩
  exact h.star.mul h

variable (s : S) {z : Model B} (hz : (unitary Ω hΩ s).symm z ∈ (chartAt B s).target)
include hz

private theorem chartMap_squared (v : Model B) :
    ContDiffAt ℝ ∞ (fun z => ‖rawMap Ω hΩ s z v‖ ^ 2) z := by
  let c := chartAt B s
  let U := unitary Ω hΩ s
  have hx : U.symm z ∈ c.target := hz
  have hp := (regularity_plot hΩ.1 c.open_target (p := c.symm) contMDiffOn_chart_symm).1
  have h := hp.contDiffAt (c.open_target.mem_nhds hx)
  let a := U.symm v
  have hv := (ContinuousAlternatingMap.apply ℝ B ℝ ![a,I • a]).contDiff.contDiffAt.comp _
    (h.comp z (U.symm.contDiff.contDiffAt.restrict_scalars ℝ))
  apply hv.congr_of_eventuallyEq
  filter_upwards [U.symm.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hx)] with w hw
  let x := U.symm w
  change ‖unitary Ω hΩ (c.symm x) (backD s x a)‖ ^ 2 = plot Ω c.symm x ![a,I • a]
  rw [unitary_norm]
  change _ = val Ω (c.symm x) (D B B c.symm x ∘ ![a,I • a])
  congr 1
  funext i
  fin_cases i <;> simp only [Function.comp_apply, c, backD_real s x hw]
  · rfl
  · exact (map_smul (backD s x) I a).symm

private theorem chartMap_real (v w : Model B) :
    ContDiffAt ℝ ∞ (fun z => (inner ℂ (rawMap Ω hΩ s z v) (rawMap Ω hΩ s z w)).re)
      z := by
  have h := (((chartMap_squared Ω hΩ s hz (v+w)).sub (chartMap_squared Ω hΩ s hz v)).sub
    (chartMap_squared Ω hΩ s hz w)).div_const 2
  apply h.congr_of_eventuallyEq
  filter_upwards with x
  simp only [map_add, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
  ring

private theorem chartMap_complex (v w : Model B) :
    ContDiffAt ℝ ∞ (fun z => inner ℂ (rawMap Ω hΩ s z v) (rawMap Ω hΩ s z w))
      z := by
  have h := (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (chartMap_real Ω hΩ s hz v w)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (chartMap_real Ω hΩ s hz (I • v) w)).mul
      (contDiffAt_const (c := I)))
  apply h.congr_of_eventuallyEq
  filter_upwards with x
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, map_smul, inner_smul_left,
    Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.re_add_im]

theorem rawMetric_smooth :
    ContDiffAt ℝ ∞ (rawMetric Ω hΩ s) z := by
  let e := stdOrthonormalBasis ℂ (Model B)
  let F := rawMap Ω hΩ s
  let L := fun z => ∑ j, ∑ i, inner ℂ (F z (e i)) (F z (e j)) •
    InnerProductSpace.rankOne ℂ (e i) (e j)
  have he : rawMetric Ω hΩ s = L := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    let A := rawMetric Ω hΩ s z
    have h (i j) : inner ℂ (F z (e i)) (F z (e j)) = e.repr (A (e j)) i := by
      rw [OrthonormalBasis.repr_apply_apply]
      exact (ContinuousLinearMap.adjoint_inner_right (F z) (e i) (F z (e j))).symm
    simp only [L,h,sum_apply,smul_apply,
      InnerProductSpace.rankOne_apply]
    have ht (j) : ∑ i, e.repr (A (e j)) i • inner ℂ (e j) v • e i =
        e.repr v j • A (e j) := by
      simp_rw [smul_comm (_ : ℂ) (inner ℂ (e j) v), ← Finset.smul_sum]
      rw [e.sum_repr, OrthonormalBasis.repr_apply_apply]
    simp only [ht, ← map_smul A, ← map_sum, e.sum_repr]
    rfl
  rw [he]
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro i _
  exact (chartMap_complex Ω hΩ s hz (e i) (e j)).smul contDiffAt_const

end Charts

end NonlinearBKNMorphism.Schwarz



