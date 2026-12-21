import NonlinearBKNMorphism.Geometry.Energy.HiggsTangentQuadraticDifferential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Ring

/-!
Joint moduli spaces of stable Higgs bundles, Lemma 6.24, line 2749,
citing CTW25, Proposition 7.4. This is the well-definedness of the
Beltrami integral used in differentiating the quadratic invariant.

The holomorphic atlas and quadratic differentials are those of
HiggsTangentQuadraticDifferential. The atlas can contain all compatible
charts used by the partitions. The surface is compact and Hausdorff.
We use the Dolbeault presentation of tangent classes and the convention
dz ∧ dż = -2i dx ∧ dy.

The local Stokes argument uses translation invariance, Fubini and
the one-dimensional fundamental theorem of calculus.
-/

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology ContDiff ComplexConjugate BigOperators
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

universe u v w w' d

namespace NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable {X : Type u} [TopologicalSpace X] {ι : Type v}
variable {j : CurveAtlas X ι}
variable {A : Type w} {B : Type w'}

/-- The coefficient of the antiholomorphic differential of a scalar. -/
def delBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

private def multR (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ

private lemma multR_apply (a z : ℂ) : multR a z = z * a := rfl

private lemma realDerivative {f : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ f z) :
    HasFDerivAt f (multR (deriv f z)) z := by
  exact h.hasDerivAt.hasFDerivAt.restrictScalars ℝ

private lemma det_multR (a : ℂ) : |(multR a).det| = Complex.normSq a := by
  have hd : (multR a).det = Complex.normSq a := by
    change LinearMap.det (multR a).toLinearMap = Complex.normSq a
    have r0 (z : ℂ) : Complex.basisOneI.repr z 0 = z.re := by
      first | rfl | simp
    have r1 (z : ℂ) : Complex.basisOneI.repr z 1 = z.im := by
      first | rfl | simp
    have b0 : Complex.basisOneI 0 = (1 : ℂ) := by simp
    have b1 : Complex.basisOneI 1 = I := by simp
    have ha (z : ℂ) : (multR a).toLinearMap z = z * a := rfl
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, ha, multR_apply, r0, r1, b0, b1,
      Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
  rw [hd, abs_of_nonneg (Complex.normSq_nonneg a)]

private lemma realSmooth {f : ℂ → ℂ} {z : ℂ}
    (h : AnalyticAt ℂ f z) : ContDiffAt ℝ ∞ f z := by
  have hh : ContDiffAt ℂ ∞ f z := h.contDiffAt
  exact hh.restrict_scalars ℝ

private lemma smoothEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (he : f =ᶠ[𝓝 z] g)
    (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ f z := by
  exact hg.congr_of_eventuallyEq he

private lemma smoothD {f : ℂ → ℂ} {z : ℂ}
    (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (fderiv ℝ f) z := by
  exact h.fderiv_right (by simp)

private lemma smoothBar {f : ℂ → ℂ} {z : ℂ}
    (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (delBar f) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y 1) z :=
    (smoothD h).clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y I) z :=
    (smoothD h).clm_apply contDiffAt_const
  unfold delBar
  exact contDiffAt_const.mul (h1.add (contDiffAt_const.mul hI))

private lemma bar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    delBar f z = delBar g z := by
  unfold delBar
  rw [h.fderiv_eq]

private lemma bar_zero (z : ℂ) : delBar (fun _ => 0) z = 0 := by
  simp [delBar]

private lemma bar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delBar (fun y => f y + g y) z = delBar f z + delBar g z := by
  have hd : HasFDerivAt (fun y => f y + g y)
      (fderiv ℝ f z + fderiv ℝ g z) z :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  unfold delBar
  rw [hd.fderiv]
  simp only [add_apply]
  ring

private lemma bar_sum (s : Finset A) (f : A → ℂ → ℂ) (z : ℂ)
    (h : ∀ a, DifferentiableAt ℝ (f a) z) :
    DifferentiableAt ℝ (fun y => ∑ a ∈ s, f a y) z ∧
      delBar (fun y => ∑ a ∈ s, f a y) z = ∑ a ∈ s, delBar (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by apply differentiableAt_const, bar_zero z⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(h a).add ih.1, by rw [bar_add (h a) ih.1, ih.2]⟩

/-- A holomorphic factor has zero antiholomorphic derivative. -/
private lemma bar_mul_hol {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g z) :
    delBar (fun y => f y * g y) z = f z * delBar g z := by
  change delBar (f * g) z = f z * delBar g z
  unfold delBar
  rw [((realDerivative hf).mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, multR_apply]
  calc
    _ = f z * ((2 : ℂ)⁻¹ * (fderiv ℝ g z 1 + I * fderiv ℝ g z I)) +
        (2 : ℂ)⁻¹ * g z * deriv f z * (1 + I * I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private lemma expandReal (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L I := by
  calc
    L z = L (z.re • (1 : ℂ) + z.im • I) := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    _ = _ := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

private lemma bar_comp_hol {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g (f z)) :
    delBar (g ∘ f) z = conj (deriv f z) * delBar g (f z) := by
  have hc : conj (deriv f z) =
      ((deriv f z).re : ℂ) - ((deriv f z).im : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  unfold delBar
  rw [(hg.hasFDerivAt.comp z (realDerivative hf)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, multR_apply, one_mul]
  rw [expandReal (fderiv ℝ g (f z)) (deriv f z),
    expandReal (fderiv ℝ g (f z)) (I * deriv f z), hc]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, Complex.ofReal_neg]
  calc
    _ = (((deriv f z).re : ℂ) - ((deriv f z).im : ℂ) * I) *
        ((2 : ℂ)⁻¹ * (fderiv ℝ g (f z) 1 + I * fderiv ℝ g (f z) I)) +
        (2 : ℂ)⁻¹ * ((deriv f z).im : ℂ) * fderiv ℝ g (f z) I *
          (1 + I * I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private abbrev transition (j : CurveAtlas X ι) (i k : ι) :
    OpenPartialHomeomorph ℂ ℂ :=
  (j.e i).symm.trans (j.e k)

private lemma transition_analytic (j : CurveAtlas X ι) (i k : ι)
    {z : ℂ} (hz : z ∈ (transition j i k).source) :
    AnalyticAt ℂ (transition j i k : ℂ → ℂ) z := by
  have h : DifferentiableOn ℂ (transition j i k : ℂ → ℂ)
      (transition j i k).source := by
    intro y hy
    have hd := j.compatible i k ((j.e i).symm y)
      ((j.e i).map_target hy.1) hy.2
    rw [(j.e i).right_inv hy.1] at hd
    exact hd.differentiableWithinAt
  exact h.analyticAt ((transition j i k).open_source.mem_nhds hz)

private lemma quad_smooth (q : quadratic j) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : ContDiffAt ℝ ∞ (q.val i) z := by
  have h : DifferentiableOn ℂ (q.val i) (j.e i).target :=
    fun y hy => (q.property.2.1 i y hy).differentiableWithinAt
  exact realSmooth (h.analyticAt ((j.e i).open_target.mem_nhds hz))

/-- Smooth coefficients of a section of the holomorphic tangent line. -/
structure TangentField (j : CurveAtlas X ι) where
  v : ι → ℂ → ℂ
  smooth : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (v i) z
  law : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    j.jac i k x * v i (j.e i x) = v k (j.e k x)

/-- Smooth coefficients of m dż ⊗ ∂z, with the transition law
written after multiplication by the holomorphic Jacobian. -/
structure BeltramiRep (j : CurveAtlas X ι) where
  v : ι → ℂ → ℂ
  smooth : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (v i) z
  law : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    j.jac i k x * v i (j.e i x) = conj (j.jac i k x) * v k (j.e k x)

private lemma field_bar_law (V : TangentField j) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    j.jac i k x * delBar (V.v i) (j.e i x) =
      conj (j.jac i k x) * delBar (V.v k) (j.e k x) := by
  let t := transition j i k
  have hz : j.e i x ∈ t.source := by
    refine ⟨(j.e i).map_source hi, ?_⟩
    change (j.e i).symm (j.e i x) ∈ (j.e k).source
    rwa [(j.e i).left_inv hi]
  have ht : t (j.e i x) = j.e k x := by
    change j.e k ((j.e i).symm (j.e i x)) = j.e k x
    rw [(j.e i).left_inv hi]
  have ha : AnalyticAt ℂ (t : ℂ → ℂ) (j.e i x) :=
    transition_analytic j i k hz
  have he : (fun y => deriv (t : ℂ → ℂ) y * V.v i y) =ᶠ[𝓝 (j.e i x)]
      (V.v k ∘ (t : ℂ → ℂ)) := by
    filter_upwards [t.open_source.mem_nhds hz] with y hy
    have h := V.law i k ((j.e i).symm y) ((j.e i).map_target hy.1) hy.2
    unfold CurveAtlas.jac at h
    rw [(j.e i).right_inv hy.1] at h
    exact h
  have hi' : DifferentiableAt ℝ (V.v i) (j.e i x) :=
    (V.smooth i _ ((j.e i).map_source hi)).differentiableAt (by simp)
  have hk' : DifferentiableAt ℝ (V.v k) (t (j.e i x)) := by
    rw [ht]
    exact (V.smooth k _ ((j.e k).map_source hk)).differentiableAt (by simp)
  have h := bar_congr he
  rw [bar_mul_hol ha.deriv.differentiableAt hi',
    bar_comp_hol ha.differentiableAt hk', ht] at h
  exact h

/-- The Dolbeault derivative of a smooth vector field. -/
def exactRep (V : TangentField j) : BeltramiRep j where
  v i := delBar (V.v i)
  smooth i z hz := smoothBar (V.smooth i z hz)
  law := field_bar_law V

def shift (m : BeltramiRep j) (V : TangentField j) : BeltramiRep j where
  v i z := m.v i z + (exactRep V).v i z
  smooth i z hz := (m.smooth i z hz).add ((exactRep V).smooth i z hz)
  law i k x hi hk := by
    rw [mul_add, mul_add, m.law i k x hi hk, (exactRep V).law i k x hi hk]

/-- Equality on the coordinate patches modulo a smooth infinitesimal
coordinate change. Coefficient values outside the patches are immaterial. -/
def RepChange (m n : BeltramiRep j) : Prop :=
  ∃ V : TangentField j, ∀ i z, z ∈ (j.e i).target →
    n.v i z = m.v i z + (exactRep V).v i z

/-- The Dolbeault presentation of the real tangent classes at j. -/
abbrev RealTangent (j : CurveAtlas X ι) := Quot (RepChange (j := j))

def classOf (m : BeltramiRep j) : RealTangent j :=
  Quot.mk (RepChange (j := j)) m

private lemma shift_class (m : BeltramiRep j) (V : TangentField j) :
    classOf (shift m V) = classOf m := by
  apply Eq.symm
  exact Quot.sound (show RepChange m (shift m V) from
    ⟨V, fun _ _ _ => rfl⟩)

private lemma compact_image (e : OpenPartialHomeomorph X ℂ)
    {K : Set X} (hc : IsCompact K) (hs : K ⊆ e.source) :
    IsCompact (e '' K) :=
  hc.image_of_continuousOn (e.continuousOn.mono hs)

private lemma image_inside (e : OpenPartialHomeomorph X ℂ)
    {K : Set X} (hs : K ⊆ e.source) : e '' K ⊆ e.target := by
  rintro _ ⟨x, hx, rfl⟩
  exact e.map_source (hs hx)

private lemma near_zero {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    {z : ℂ} (hz : z ∉ K) : f =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds
    (show z ∈ Kᶜ from hz)] with y hy
  exact h0 y hy

private lemma avoid_compact [T2Space X] (e : OpenPartialHomeomorph X ℂ)
    {K : Set X} (hc : IsCompact K) {z : ℂ} (hz : z ∈ e.target)
    (hx : e.symm z ∉ K) : ∀ᶠ y in 𝓝 z, e.symm y ∉ K := by
  have h : Tendsto (e.symm : ℂ → X) (𝓝 z) (𝓝 (e.symm z)) :=
    e.symm.continuousAt hz
  exact h.eventually (show ∀ᶠ x in 𝓝 (e.symm z), x ∉ K from
    hc.isClosed.isOpen_compl.mem_nhds (show e.symm z ∈ Kᶜ from hx))

private lemma on_target (e : OpenPartialHomeomorph X ℂ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ e.target) : e.target.indicator f =ᶠ[𝓝 z] f := by
  filter_upwards [e.open_target.mem_nhds hz] with y hy
  exact Set.indicator_of_mem hy f

private lemma extension_zero (e : OpenPartialHomeomorph X ℂ) {K : Set X}
    (f : ℂ → ℂ) (h0 : ∀ z ∈ e.target, e.symm z ∉ K → f z = 0) :
    ∀ z, z ∉ e '' K → e.target.indicator f z = 0 := by
  intro z hz
  by_cases ht : z ∈ e.target
  · rw [Set.indicator_of_mem ht]
    exact h0 z ht (fun h => hz ⟨e.symm z, h, e.right_inv ht⟩)
  · simp [ht]

private lemma extension_smooth (e : OpenPartialHomeomorph X ℂ) {K : Set X}
    (hc : IsCompact K) (hs : K ⊆ e.source) (f : ℂ → ℂ)
    (h0 : ∀ z ∈ e.target, e.symm z ∉ K → f z = 0)
    (hf : ∀ z ∈ e.target, ContDiffAt ℝ ∞ f z) :
    ∀ z, ContDiffAt ℝ ∞ (e.target.indicator f) z := by
  intro z
  by_cases hz : z ∈ e.target
  · exact smoothEq (on_target e f hz) (hf z hz)
  · have h : z ∉ e '' K := fun h => hz (image_inside e hs h)
    exact smoothEq (near_zero (compact_image e hc hs) (extension_zero e f h0) h)
      contDiffAt_const

private lemma compact_integrable {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    (hf : Continuous f) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support f))
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro z hz
  by_contra h
  exact hz (h0 z h)

private lemma extension_integrable (e : OpenPartialHomeomorph X ℂ) {K : Set X}
    (hc : IsCompact K) (hs : K ⊆ e.source) (f : ℂ → ℂ)
    (h0 : ∀ z ∈ e.target, e.symm z ∉ K → f z = 0)
    (hf : ∀ z ∈ e.target, ContDiffAt ℝ ∞ f z) :
    Integrable (e.target.indicator f) := by
  apply compact_integrable (compact_image e hc hs) (extension_zero e f h0)
  exact continuous_iff_continuousAt.mpr fun z =>
    (extension_smooth e hc hs f h0 hf z).continuousAt

private lemma translated_integrable {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    (hf : Continuous f) (a : ℂ) : Integrable (fun z => f (a + z)) := by
  have hk : IsCompact ((fun z : ℂ => z - a) '' K) :=
    hc.image (show Continuous (fun z : ℂ => z - a) from
      continuous_id.sub continuous_const)
  refine compact_integrable hk ?_ (hf.comp (continuous_const.add continuous_id))
  intro z hz
  apply h0
  intro h
  exact hz ⟨a + z, h, by ring⟩

private lemma translated_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℂ → E) (a : ℂ) :
    (∫ z : ℂ, f (a + z)) = ∫ z : ℂ, f z := by
  apply integral_add_left_eq_self

/-- Integrate a directional derivative by sweeping the segment from z
through z + v. Fubini and translation invariance make the two endpoint
integrals cancel. Compact support supplies all integrability conditions. -/
private lemma direction_integral {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    (hf : ∀ z, ContDiffAt ℝ ∞ f z) (v : ℂ) :
    Integrable (fun z => fderiv ℝ f z v) ∧
      (∫ z, fderiv ℝ f z v) = 0 := by
  let g : ℂ → ℂ := fun z => fderiv ℝ f z v
  have hfc : Continuous f :=
    continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hs : ContDiffAt ℝ ∞ g z :=
      (smoothD (hf z)).clm_apply contDiffAt_const
    exact hs.continuousAt
  have hg0 : ∀ z, z ∉ K → g z = 0 := by
    intro z hz
    change fderiv ℝ f z v = 0
    rw [(near_zero hc h0 hz).fderiv_eq]
    simp
  refine ⟨compact_integrable hc hg0 hgc, ?_⟩
  change (∫ z : ℂ, g z) = 0
  have hp : Integrable (fun p : ℝ × ℂ => g (p.1 • v + p.2))
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        (volume : Measure ℂ)) := by
    have ht : Continuous (fun p : ℝ × ℂ => p.1 • v + p.2) :=
      (continuous_fst.smul continuous_const).add continuous_snd
    have hh : Continuous (fun p : ℝ × ℂ => g (p.1 • v + p.2)) :=
      hgc.comp ht
    refine (integrable_prod_iff hh.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun t =>
        translated_integrable hc hg0 hgc (t • v)
    · have he : (fun t : ℝ => ∫ z : ℂ, ‖g (t • v + z)‖) =
          (fun _ : ℝ => ∫ z : ℂ, ‖g z‖) :=
        funext fun t => translated_integral (fun z => ‖g z‖) (t • v)
      change Integrable (fun t : ℝ => ∫ z : ℂ, ‖g (t • v + z)‖)
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))
      rw [he]
      haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ioc]
        simp
      exact integrable_const _
  have hline (z : ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => f (s • v + z)) (g (t • v + z)) t := by
    let L : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight v
    have hs : HasDerivAt (fun s : ℝ => s • v) v t := by
      have hL : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
        L.hasFDerivAt.hasDerivAt
      simpa only [one_smul] using hL
    have hd : DifferentiableAt ℝ f (t • v + z) :=
      (hf _).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt t (hs.add_const z)
  have hsegment (z : ℂ) :
      (∫ t in Ioc (0 : ℝ) 1, g (t • v + z)) = f (v + z) - f z := by
    have ht : Continuous (fun t : ℝ => t • v + z) :=
      (continuous_id.smul continuous_const).add continuous_const
    have hi : IntervalIntegrable (fun t : ℝ => g (t • v + z)) volume 0 1 :=
      (hgc.comp ht).intervalIntegrable _ _
    have hft : (∫ t in (0 : ℝ)..1, g (t • v + z)) =
        f ((1 : ℝ) • v + z) - f ((0 : ℝ) • v + z) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => f (t • v + z)) (fun t _ => hline z t) hi
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    simpa only [one_smul, zero_smul, zero_add] using hft
  calc
    (∫ z : ℂ, g z) =
        (∫ t in Ioc (0 : ℝ) 1, ∫ z : ℂ, g (t • v + z)) := by
      have he (t : ℝ) : (∫ z : ℂ, g (t • v + z)) = ∫ z : ℂ, g z :=
        translated_integral g (t • v)
      simp_rw [he]
      rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      simp [intervalIntegral.integral_const]
    _ = ∫ z : ℂ, ∫ t in Ioc (0 : ℝ) 1, g (t • v + z) := by
      apply integral_integral_swap
      exact hp
    _ = ∫ z : ℂ, (f (v + z) - f z) := by
      exact integral_congr_ae (Eventually.of_forall hsegment)
    _ = 0 := by
      rw [integral_sub (translated_integrable hc h0 hfc v)
        (compact_integrable hc h0 hfc), translated_integral f v, sub_self]

/-- The coordinate-plane version of Stokes for the primitive f dz. -/
private lemma plane_stokes {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    (hf : ∀ z, ContDiffAt ℝ ∞ f z) : (∫ z, delBar f z) = 0 := by
  obtain ⟨h1, e1⟩ := direction_integral hc h0 hf 1
  obtain ⟨hI, eI⟩ := direction_integral hc h0 hf I
  unfold delBar
  rw [integral_const_mul, integral_add h1 (hI.const_mul I),
    integral_const_mul, e1, eI]
  simp

/-- A nonnegative smooth cutoff supported on a compact subset of one chart. -/
structure Cut (j : CurveAtlas X ι) where
  i : ι
  K : Set X
  compact : IsCompact K
  inside : K ⊆ (j.e i).source
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  vanish : ∀ x, x ∉ K → w x = 0
  smooth : ∀ k z, z ∈ (j.e k).target →
    ContDiffAt ℝ ∞ (fun y => w ((j.e k).symm y)) z

def Cut.c (p : Cut j) (x : X) : ℂ := (p.w x : ℂ)

private def SmoothWeight (j : CurveAtlas X ι) (r : X → ℂ) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    ContDiffAt ℝ ∞ (fun y => r ((j.e i).symm y)) z

private lemma Cut.smoothC (p : Cut j) : SmoothWeight j p.c := by
  intro i z hz
  have h : ContDiffAt ℝ ∞ (fun t : ℝ => (t : ℂ)) (p.w ((j.e i).symm z)) :=
    Complex.ofRealCLM.contDiff.contDiffAt
  exact h.comp z (p.smooth i z hz)

private lemma Cut.c_zero (p : Cut j) {x : X} (h : x ∉ p.K) : p.c x = 0 := by
  simp [Cut.c, p.vanish x h]

private lemma Cut.continuous (p : Cut j) : Continuous p.w := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, hi⟩ := j.cover x
  have h : Tendsto (fun y => p.w ((j.e i).symm (j.e i y))) (𝓝 x)
      (𝓝 (p.w ((j.e i).symm (j.e i x)))) :=
    (p.smooth i _ ((j.e i).map_source hi)).continuousAt.comp
      ((j.e i).continuousAt hi)
  rw [(j.e i).left_inv hi] at h
  change Tendsto p.w (𝓝 x) (𝓝 (p.w x))
  apply h.congr'
  filter_upwards [(j.e i).open_source.mem_nhds hi] with y hy
  rw [(j.e i).left_inv hy]

/-- A locally finite subordinate smooth partition. Different cutoffs
may use the same chart, and the index type may be infinite. -/
structure AtlasPartition (j : CurveAtlas X ι) (A : Type w) where
  p : A → Cut j
  locallyFinite : ∀ x : X, ∃ (U : Set X) (s : Finset A),
    IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ a ∉ s, (p a).w y = 0
  total : ∀ x : X, (∑' a : A, (p a).w x) = 1

private lemma smooth_real_sum (s : Finset A) (f : A → ℂ → ℝ) (z : ℂ)
    (h : ∀ a, ContDiffAt ℝ ∞ (f a) z) :
    ContDiffAt ℝ ∞ (fun y => ∑ a ∈ s, f a y) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private lemma exists_cut [T2Space X] (j : CurveAtlas X ι) (x : X) :
    ∃ p : Cut j, 0 < p.w x := by
  obtain ⟨i, hi⟩ := j.cover x
  let e := j.e i
  have he : x ∈ e.source := hi
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source he))
  let b : ContDiffBump (e x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let K := e.symm '' Metric.closedBall (e x) r
  have hK : IsCompact K :=
    (isCompact_closedBall (e x) r).image_of_continuousOn
      (e.symm.continuousOn.mono hball)
  have hsub : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  let w : X → ℝ := e.source.indicator (fun y => b (e y))
  have h0 : ∀ y, y ∉ K → w y = 0 := by
    intro y hy
    by_cases h : y ∈ e.source
    · rw [show w y = b (e y) from Set.indicator_of_mem h (fun a => b (e a))]
      by_contra hb
      have hm : e y ∈ Function.support (b : ℂ → ℝ) := hb
      rw [b.support_eq] at hm
      exact hy ⟨e y, Metric.ball_subset_closedBall hm, e.left_inv h⟩
    · simp [w, h]
  have hsm : ∀ k z, z ∈ (j.e k).target →
      ContDiffAt ℝ ∞ (fun y => w ((j.e k).symm y)) z := by
    intro k z hz
    by_cases h : (j.e k).symm z ∈ e.source
    · have ht : z ∈ (transition j k i).source := ⟨hz, h⟩
      have hb : ContDiff ℝ ∞ (b : ℂ → ℝ) := b.contDiff
      have hc : ContDiffAt ℝ ∞ (fun y => b (e ((j.e k).symm y))) z :=
        hb.contDiffAt.comp z (realSmooth (transition_analytic j k i ht))
      refine smoothEq ?_ hc
      filter_upwards [(transition j k i).open_source.mem_nhds ht] with y hy
      have hy' : (j.e k).symm y ∈ e.source := hy.2
      exact Set.indicator_of_mem hy' (fun a : X => b (e a))
    · have hn : (j.e k).symm z ∉ K := fun hK' => h (hsub hK')
      refine smoothEq (g := fun _ : ℂ => (0 : ℝ)) ?_ contDiffAt_const
      filter_upwards [avoid_compact (j.e k) hK hz hn] with y hy
      exact h0 _ hy
  have hn : ∀ y, 0 ≤ w y := by
    intro y
    by_cases h : y ∈ e.source
    · rw [show w y = b (e y) from Set.indicator_of_mem h (fun a => b (e a))]
      apply b.nonneg
    · simp [w, h]
  refine ⟨⟨i, K, hK, hsub, w, hn, h0, hsm⟩, ?_⟩
  change 0 < w x
  have h1 : b (e x) = 1 := by
    apply b.one_of_mem_closedBall
    exact Metric.mem_closedBall_self (half_pos hr).le
  rw [show w x = b (e x) from Set.indicator_of_mem he (fun a => b (e a)), h1]
  exact zero_lt_one

/-- Normalize a finite cover of positive coordinate bumps to obtain
a partition for the definition of the descended functional. -/
private lemma exists_partition [CompactSpace X] [T2Space X] (j : CurveAtlas X ι) :
    Nonempty (AtlasPartition j X) := by
  classical
  let b : X → Cut j := fun x => Classical.choose (exists_cut j x)
  have hb (x : X) : 0 < (b x).w x := Classical.choose_spec (exists_cut j x)
  let U : X → Set X := fun x => {y | 0 < (b x).w y}
  have ho (x : X) : IsOpen (U x) := isOpen_lt continuous_const (b x).continuous
  have hcover : (Set.univ : Set X) ⊆ ⋃ x : X, U x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hb x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  let d : X → ℝ := fun y => ∑ x ∈ s, (b x).w y
  have hd (y : X) : 0 < d y := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
    obtain ⟨hxs, hy⟩ := Set.mem_iUnion.mp hx
    exact Finset.sum_pos' (fun a _ => (b a).nonneg y) ⟨x, hxs, hy⟩
  have hds (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (fun y => d ((j.e i).symm y)) z :=
    smooth_real_sum s (fun a y => (b a).w ((j.e i).symm y)) z
      (fun a => (b a).smooth i z hz)
  let g : X → Cut j := fun x => {
    i := (b x).i
    K := (b x).K
    compact := (b x).compact
    inside := (b x).inside
    w := fun y => if x ∈ s then (b x).w y / d y else 0
    nonneg := by
      intro y
      split
      · exact div_nonneg ((b x).nonneg y) (hd y).le
      · exact le_rfl
    vanish := by
      intro y hy
      simp [(b x).vanish y hy]
    smooth := by
      intro i z hz
      by_cases h : x ∈ s
      · simp only [if_pos h]
        exact ((b x).smooth i z hz).div (hds i z hz) (hd _).ne'
      · simp only [if_neg h]
        exact contDiffAt_const }
  have hg (a : X) (ha : a ∉ s) (y : X) : (g a).w y = 0 := by
    simp [g, ha]
  refine ⟨⟨g, fun y => ⟨Set.univ, s, isOpen_univ, Set.mem_univ y,
    fun z _ a ha => hg a ha z⟩, ?_⟩⟩
  intro y
  have hsum : (∑' a : X, (g a).w y) = ∑ a ∈ s, (g a).w y := by
    apply tsum_eq_sum
    exact fun a ha => hg a ha y
  rw [hsum]
  calc
    _ = ∑ a ∈ s, (b a).w y / d y := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [g, ha]
    _ = 1 := by
      rw [← Finset.sum_div]
      exact div_self (hd y).ne'

private def chosen [CompactSpace X] [T2Space X] (j : CurveAtlas X ι) :
    AtlasPartition j X :=
  Classical.choice (exists_partition j)

/-- Compactness leaves only finitely many possibly nonzero cutoffs
in any locally finite family. -/
private lemma AtlasPartition.finite_active [CompactSpace X] (P : AtlasPartition j A) :
    ∃ s : Finset A, ∀ a ∉ s, ∀ x, (P.p a).w x = 0 := by
  classical
  let U : X → Set X := fun x => Classical.choose (P.locallyFinite x)
  let t : X → Finset A := fun x =>
    Classical.choose (Classical.choose_spec (P.locallyFinite x))
  have h (x : X) : IsOpen (U x) ∧ x ∈ U x ∧
      ∀ y ∈ U x, ∀ a ∉ t x, (P.p a).w y = 0 :=
    Classical.choose_spec (Classical.choose_spec (P.locallyFinite x))
  have hc : (Set.univ : Set X) ⊆ ⋃ x : X, U x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, (h x).2.1⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (h x).1) hc
  refine ⟨s.biUnion t, ?_⟩
  intro a ha y
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨hxs, hy⟩ := Set.mem_iUnion.mp hx
  exact (h x).2.2 y hy a (fun hat => ha (Finset.mem_biUnion.mpr ⟨x, hxs, hat⟩))

private def AtlasPartition.active [CompactSpace X] (P : AtlasPartition j A) : Finset A :=
  Classical.choose P.finite_active

private lemma AtlasPartition.inactive [CompactSpace X] (P : AtlasPartition j A) :
    ∀ a ∉ P.active, ∀ x, (P.p a).w x = 0 :=
  Classical.choose_spec P.finite_active

private lemma AtlasPartition.one [CompactSpace X] (P : AtlasPartition j A) (x : X) :
    (∑ a ∈ P.active, (P.p a).c x) = 1 := by
  have h : (∑' a : A, (P.p a).w x) = ∑ a ∈ P.active, (P.p a).w x := by
    apply tsum_eq_sum
    exact fun a ha => P.inactive a ha x
  have hx := h.symm.trans (P.total x)
  change (∑ a ∈ P.active, (algebraMap ℝ ℂ) ((P.p a).w x)) = (1 : ℂ)
  rw [← map_sum, hx, map_one]

private def density (q : quadratic j) (m : BeltramiRep j) (i : ι) (z : ℂ) : ℂ :=
  q.val i z * m.v i z

/-- The coefficient product picks up precisely the real area Jacobian. -/
private lemma density_change (q : quadratic j) (m : BeltramiRep j)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    density q m i (j.e i x) =
      (j.jac i k x * conj (j.jac i k x)) * density q m k (j.e k x) := by
  unfold density
  rw [q.property.2.2 i k x hi hk]
  calc
    _ = (j.jac i k x * m.v i (j.e i x)) *
        (j.jac i k x * q.val k (j.e k x)) := by ring
    _ = _ := by rw [m.law i k x hi hk]; ring

private def plane (q : quadratic j) (m : BeltramiRep j) (i : ι)
    (r : X → ℂ) : ℂ → ℂ :=
  (j.e i).target.indicator (fun z => r ((j.e i).symm z) * density q m i z)

private def Located (q : quadratic j) (m : BeltramiRep j) (r : X → ℂ)
    (K : Set X) : Prop :=
  ∀ i z, z ∈ (j.e i).target → (j.e i).symm z ∉ K →
    r ((j.e i).symm z) * density q m i z = 0

private lemma cut_located (q : quadratic j) (m : BeltramiRep j) (p : Cut j) :
    Located q m p.c p.K := by
  intro i z hz hx
  rw [p.c_zero hx, zero_mul]

private lemma located_mul {q : quadratic j} {m : BeltramiRep j}
    {r : X → ℂ} {K : Set X} (h : Located q m r K) (u : X → ℂ) :
    Located q m (fun x => u x * r x) K := by
  intro i z hz hx
  rw [mul_assoc, h i z hz hx, mul_zero]

private lemma plane_integrable (q : quadratic j) (m : BeltramiRep j)
    (i : ι) (r : X → ℂ) {K : Set X} (hc : IsCompact K)
    (hs : K ⊆ (j.e i).source) (hr : SmoothWeight j r) (h0 : Located q m r K) :
    Integrable (plane q m i r) := by
  refine extension_integrable (j.e i) hc hs
    (fun z => r ((j.e i).symm z) * density q m i z) (h0 i) ?_
  intro z hz
  exact (hr i z hz).mul ((quad_smooth q i z hz).mul (m.smooth i z hz))

private lemma piece_integrable (q : quadratic j) (m : BeltramiRep j) (p : Cut j) :
    Integrable (plane q m p.i p.c) :=
  plane_integrable q m p.i p.c p.compact p.inside p.smoothC (cut_located q m p)

private lemma integrate_finset (s : Finset A) (f : A → ℂ → ℂ)
    (h : ∀ a, Integrable (f a)) :
    Integrable (fun z => ∑ a ∈ s, f a z) ∧
      (∫ z, ∑ a ∈ s, f a z) = ∑ a ∈ s, ∫ z, f a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(h a).add ih.1, by rw [integral_add (h a) ih.1, ih.2]⟩

private lemma restrict_overlap (q : quadratic j) (m : BeltramiRep j)
    (i k : ι) (r : X → ℂ) {K : Set X}
    (h : Located q m r K) (hs : K ⊆ (j.e k).source) :
    (∫ z, plane q m i r z) =
      ∫ z in (transition j i k).source, plane q m i r z := by
  rw [← integral_indicator (transition j i k).open_source.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (transition j i k).source
  · exact (Set.indicator_of_mem hz _).symm
  · have h0 : plane q m i r z = 0 := by
      by_cases hi : z ∈ (j.e i).target
      · rw [plane, Set.indicator_of_mem hi]
        exact h i z hi (fun hx => hz ⟨hi, hs hx⟩)
      · simp [plane, hi]
    exact h0.trans (Set.indicator_of_notMem hz (plane q m i r)).symm

/-- Real change of variables on the overlap, using the determinant
of multiplication by the complex transition derivative. -/
private lemma swap_chart (q : quadratic j) (m : BeltramiRep j)
    (i k : ι) (r : X → ℂ) {K L : Set X}
    (hK : Located q m r K) (si : K ⊆ (j.e i).source)
    (hL : Located q m r L) (sk : L ⊆ (j.e k).source) :
    (∫ z, plane q m i r z) = ∫ z, plane q m k r z := by
  rw [restrict_overlap q m i k r hL sk, restrict_overlap q m k i r hK si]
  let t := transition j i k
  change (∫ z in t.source, plane q m i r z) = ∫ z in t.target, plane q m k r z
  have ht : ∀ z ∈ t.source,
      HasFDerivAt (t : ℂ → ℂ) (multR (deriv (t : ℂ → ℂ) z)) z :=
    fun z hz => realDerivative (transition_analytic j i k hz).differentiableAt
  rw [integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    (f := t) (f' := fun z => multR (deriv (t : ℂ → ℂ) z)) ht (plane q m k r)]
  refine setIntegral_congr_fun t.open_source.measurableSet fun z hz => ?_
  have hi : z ∈ (j.e i).target := hz.1
  have hk : (j.e i).symm z ∈ (j.e k).source := hz.2
  have hy : t z ∈ (j.e k).target := (j.e k).map_source hk
  have hinv : (j.e k).symm (t z) = (j.e i).symm z := (j.e k).left_inv hk
  have hd := density_change q m i k ((j.e i).symm z) ((j.e i).map_target hi) hk
  unfold CurveAtlas.jac at hd
  rw [(j.e i).right_inv hi] at hd
  change density q m i z =
    (deriv (t : ℂ → ℂ) z * conj (deriv (t : ℂ → ℂ) z)) * density q m k (t z) at hd
  rw [Complex.mul_conj] at hd
  simp only [plane, Set.indicator_of_mem hi, Set.indicator_of_mem hy, hinv,
    hd, det_multR, Complex.real_smul]
  ring

private lemma split_chart [CompactSpace X] (P : AtlasPartition j A) (q : quadratic j)
    (m : BeltramiRep j) (i : ι) (r : X → ℂ) {K : Set X}
    (hc : IsCompact K) (hs : K ⊆ (j.e i).source)
    (hr : SmoothWeight j r) (h0 : Located q m r K) :
    (∫ z, plane q m i r z) =
      ∑ a ∈ P.active, ∫ z, plane q m i (fun x => (P.p a).c x * r x) z := by
  have hi (a : A) : Integrable (plane q m i (fun x => (P.p a).c x * r x)) :=
    plane_integrable q m i (fun x => (P.p a).c x * r x) hc hs
      (fun k z hz => ((P.p a).smoothC k z hz).mul (hr k z hz))
      (located_mul h0 (P.p a).c)
  calc
    _ = ∫ z, ∑ a ∈ P.active, plane q m i (fun x => (P.p a).c x * r x) z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ (j.e i).target
      · simp only [plane, Set.indicator_of_mem hz, mul_assoc,
          ← Finset.sum_mul, P.one, one_mul]
      · simp [plane, hz]
    _ = _ := (integrate_finset P.active
      (fun a => plane q m i (fun x => (P.p a).c x * r x)) hi).2

private lemma transfer_chart [CompactSpace X] (P : AtlasPartition j A) (q : quadratic j)
    (m : BeltramiRep j) (i : ι) (r : X → ℂ) {K : Set X}
    (hc : IsCompact K) (hs : K ⊆ (j.e i).source)
    (hr : SmoothWeight j r) (h0 : Located q m r K) :
    (∫ z, plane q m i r z) = ∑ a ∈ P.active,
      ∫ z, plane q m (P.p a).i (fun x => (P.p a).c x * r x) z := by
  rw [split_chart P q m i r hc hs hr h0]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine swap_chart q m i (P.p a).i (fun x => (P.p a).c x * r x)
    (located_mul h0 (P.p a).c) hs ?_ (P.p a).inside
  intro k z hz hx
  change (P.p a).c ((j.e k).symm z) * r ((j.e k).symm z) * density q m k z = 0
  rw [(P.p a).c_zero hx, zero_mul, zero_mul]

private def sumCharts [CompactSpace X] (P : AtlasPartition j A) (m : BeltramiRep j)
    (q : quadratic j) : ℂ :=
  ∑ a ∈ P.active, ∫ z, plane q m (P.p a).i (P.p a).c z

/-- Both partitions refine to their pairwise products. The chart
change on each product preserves its integral. -/
private lemma same_sum [CompactSpace X] (P : AtlasPartition j A) (Q : AtlasPartition j B)
    (m : BeltramiRep j) (q : quadratic j) : sumCharts P m q = sumCharts Q m q := by
  unfold sumCharts
  calc
    _ = ∑ a ∈ P.active, ∑ b ∈ Q.active,
        ∫ z, plane q m (Q.p b).i (fun x => (Q.p b).c x * (P.p a).c x) z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact transfer_chart Q q m (P.p a).i (P.p a).c (P.p a).compact
        (P.p a).inside (P.p a).smoothC (cut_located q m (P.p a))
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [split_chart P q m (Q.p b).i (Q.p b).c (Q.p b).compact
        (Q.p b).inside (Q.p b).smoothC (cut_located q m (Q.p b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h : (fun x => (Q.p b).c x * (P.p a).c x) =
          (fun x => (P.p a).c x * (Q.p b).c x) := funext fun _ => mul_comm _ _
      rw [h]

private def cutField (p : Cut j) (V : TangentField j) : TangentField j where
  v i z := p.c ((j.e i).symm z) * V.v i z
  smooth i z hz := (p.smoothC i z hz).mul (V.smooth i z hz)
  law i k x hi hk := by
    rw [(j.e i).left_inv hi, (j.e k).left_inv hk, ← V.law i k x hi hk]
    ring

private lemma cut_bar_zero [T2Space X] (p : Cut j) (V : TangentField j) (i : ι)
    (z : ℂ) (hz : z ∈ (j.e i).target) (hx : (j.e i).symm z ∉ p.K) :
    (exactRep (cutField p V)).v i z = 0 := by
  have h : (cutField p V).v i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [avoid_compact (j.e i) p.compact hz hx] with y hy
    change p.c ((j.e i).symm y) * V.v i y = 0
    rw [p.c_zero hy, zero_mul]
  exact (bar_congr h).trans (bar_zero z)

private lemma cut_bar_located [T2Space X] (q : quadratic j) (p : Cut j)
    (V : TangentField j) :
    Located q (exactRep (cutField p V)) (fun _ => 1) p.K := by
  intro i z hz hx
  rw [density, cut_bar_zero p V i z hz hx, mul_zero, mul_zero]

/-- The primitive q(X,·) has coefficient q_i X_i. Holomorphicity of
q gives ∂̄(q_i X_i) = q_i ∂̄X_i, corresponding to q∂̄X = -d(q(X,·))
in the wedge convention. A localized vector field has a compactly
supported primitive on its coordinate plane. -/
private lemma localized_stokes (q : quadratic j) (p : Cut j) (V : TangentField j) :
    (∫ z, plane q (exactRep (cutField p V)) p.i (fun _ => 1) z) = 0 := by
  let f : ℂ → ℂ := fun z => q.val p.i z * (cutField p V).v p.i z
  have h0 : ∀ z ∈ (j.e p.i).target, (j.e p.i).symm z ∉ p.K → f z = 0 := by
    intro z hz hx
    change q.val p.i z * (p.c ((j.e p.i).symm z) * V.v p.i z) = 0
    rw [p.c_zero hx, zero_mul, mul_zero]
  have hs : ∀ z ∈ (j.e p.i).target, ContDiffAt ℝ ∞ f z :=
    fun z hz => (quad_smooth q p.i z hz).mul ((cutField p V).smooth p.i z hz)
  have hK := compact_image (j.e p.i) p.compact p.inside
  have hF0 := extension_zero (j.e p.i) f h0
  have hF := extension_smooth (j.e p.i) p.compact p.inside f h0 hs
  have he : plane q (exactRep (cutField p V)) p.i (fun _ => 1) =
      delBar ((j.e p.i).target.indicator f) := by
    funext z
    by_cases hz : z ∈ (j.e p.i).target
    · rw [bar_congr (on_target (j.e p.i) f hz), plane, Set.indicator_of_mem hz, one_mul]
      exact (bar_mul_hol (q.property.2.1 p.i z hz)
        (((cutField p V).smooth p.i z hz).differentiableAt (by simp))).symm
    · have hn : z ∉ (j.e p.i) '' p.K :=
        fun h => hz (image_inside (j.e p.i) p.inside h)
      rw [bar_congr (near_zero hK hF0 hn), bar_zero]
      simp [plane, hz]
  rw [he]
  exact plane_stokes hK hF0 hF

private lemma sum_cut_zero [CompactSpace X] [T2Space X]
    (P : AtlasPartition j A) (q : quadratic j) (p : Cut j) (V : TangentField j) :
    sumCharts P (exactRep (cutField p V)) q = 0 := by
  have h := transfer_chart P q (exactRep (cutField p V)) p.i (fun _ => 1)
    p.compact p.inside (fun _ _ _ => contDiffAt_const) (cut_bar_located q p V)
  simp only [mul_one] at h
  exact h.symm.trans (localized_stokes q p V)

private lemma field_partition [CompactSpace X] (P : AtlasPartition j A)
    (V : TangentField j) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    (exactRep V).v i z = ∑ a ∈ P.active, (exactRep (cutField (P.p a) V)).v i z := by
  have he : (fun y => ∑ a ∈ P.active, (cutField (P.p a) V).v i y) = V.v i := by
    funext y
    change (∑ a ∈ P.active, (P.p a).c ((j.e i).symm y) * V.v i y) = V.v i y
    rw [← Finset.sum_mul, P.one, one_mul]
  have h := (bar_sum P.active (fun a => (cutField (P.p a) V).v i) z
    (fun a => ((cutField (P.p a) V).smooth i z hz).differentiableAt (by simp))).2
  rw [he] at h
  exact h

/-- Decompose the field itself before applying Stokes. Differentiating
the equality of fields accounts for all derivatives of the cutoffs. -/
private lemma global_stokes [CompactSpace X] [T2Space X]
    (P : AtlasPartition j A) (V : TangentField j) (q : quadratic j) :
    sumCharts P (exactRep V) q = 0 := by
  let m : A → BeltramiRep j := fun a => exactRep (cutField (P.p a) V)
  calc
    _ = ∑ a ∈ P.active, sumCharts P (m a) q := by
      unfold sumCharts
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h := (integrate_finset P.active
        (fun a => plane q (m a) (P.p b).i (P.p b).c)
        (fun a => piece_integrable q (m a) (P.p b))).2
      refine Eq.trans ?_ h
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ (j.e (P.p b).i).target
      · have he : (exactRep V).v (P.p b).i z =
            ∑ a ∈ P.active, (m a).v (P.p b).i z :=
          field_partition P V (P.p b).i z hz
        simp only [plane, Set.indicator_of_mem hz, density, he, Finset.mul_sum]
      · simp [plane, hz]
    _ = 0 := Finset.sum_eq_zero fun a _ => sum_cut_zero P q (P.p a) V

private lemma add_sums [CompactSpace X] (P : AtlasPartition j A)
    {m m₁ m₂ : BeltramiRep j} {q q₁ q₂ : quadratic j}
    (h : ∀ i z, z ∈ (j.e i).target →
      density q m i z = density q₁ m₁ i z + density q₂ m₂ i z) :
    sumCharts P m q = sumCharts P m₁ q₁ + sumCharts P m₂ q₂ := by
  unfold sumCharts
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_add (piece_integrable q₁ m₁ (P.p a))
    (piece_integrable q₂ m₂ (P.p a))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (j.e (P.p a).i).target
  · simp only [plane, Set.indicator_of_mem hz, h _ _ hz, mul_add]
  · simp [plane, hz]

private lemma smul_sum [CompactSpace X] (P : AtlasPartition j A) (m : BeltramiRep j)
    (c : ℂ) (q : quadratic j) : sumCharts P m (c • q) = c * sumCharts P m q := by
  unfold sumCharts
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (j.e (P.p a).i).target
  · have he : density (c • q) m (P.p a).i z = c * density q m (P.p a).i z :=
      mul_assoc c (q.val (P.p a).i z) (m.v (P.p a).i z)
    simp only [plane, Set.indicator_of_mem hz, he]
    ring
  · simp [plane, hz]

private def chartPair [CompactSpace X] (P : AtlasPartition j A) (m : BeltramiRep j) :
    (quadratic j) →ₗ[ℂ] ℂ where
  toFun q := (-2 * I) * sumCharts P m q
  map_add' q r := by
    change (-2 * I) * sumCharts P m (q + r) =
      (-2 * I) * sumCharts P m q + (-2 * I) * sumCharts P m r
    rw [← mul_add]
    apply congrArg (fun z : ℂ => (-2 * I) * z)
    apply add_sums
    intro i z hz
    exact add_mul (q.val i z) (r.val i z) (m.v i z)
  map_smul' c q := by
    change (-2 * I) * sumCharts P m (c • q) = c * ((-2 * I) * sumCharts P m q)
    rw [smul_sum P m c q]
    ring

private lemma change_invariant [CompactSpace X] [T2Space X]
    (P : AtlasPartition j A) {m n : BeltramiRep j}
    (h : RepChange m n) : chartPair P m = chartPair P n := by
  obtain ⟨V, hV⟩ := h
  apply LinearMap.ext
  intro q
  have ha : sumCharts P n q = sumCharts P m q + sumCharts P (exactRep V) q := by
    apply add_sums
    intro i z hz
    unfold density
    rw [hV i z hz, mul_add]
  rw [global_stokes P V q, add_zero] at ha
  exact congrArg (fun z : ℂ => (-2 * I) * z) ha.symm

/-- The descended complex-linear functional on H⁰(Σ,K_j^{⊗2}). -/
def functional [CompactSpace X] [T2Space X] (ξ : RealTangent j) :
    (quadratic j) →ₗ[ℂ] ℂ :=
  Quot.lift (chartPair (chosen j))
    (fun _ _ h => change_invariant (chosen j) h) ξ

/-- A single chart integral against the real coordinate area measure. -/
def localIntegral (p : Cut j) (m : BeltramiRep j) (q : quadratic j) : ℂ :=
  ∫ z in (j.e p.i).target,
    p.c ((j.e p.i).symm z) * (q.val p.i z * m.v p.i z)

/-- The partition sum in the wedge convention dz ∧ dż = -2i dx ∧ dy. -/
def chartIntegral (P : AtlasPartition j A) (m : BeltramiRep j)
    (q : quadratic j) : ℂ :=
  (-2 * I) * ∑' a : A, localIntegral (P.p a) m q

private lemma sum_formula [CompactSpace X] (P : AtlasPartition j A)
    (m : BeltramiRep j) (q : quadratic j) :
    (-2 * I) * sumCharts P m q = chartIntegral P m q := by
  have ht : (∑' a : A, localIntegral (P.p a) m q) =
      ∑ a ∈ P.active, localIntegral (P.p a) m q := by
    apply tsum_eq_sum
    intro a ha
    simp [localIntegral, Cut.c, P.inactive a ha]
  unfold chartIntegral sumCharts
  rw [ht]
  apply congrArg (fun z : ℂ => (-2 * I) * z)
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold plane localIntegral density
  exact integral_indicator (j.e (P.p a).i).open_target.measurableSet

private lemma formula [CompactSpace X] [T2Space X]
    (ξ : RealTangent j) (m : BeltramiRep j) (hm : classOf m = ξ)
    (P : AtlasPartition j A) (q : quadratic j) :
    chartIntegral P m q = functional ξ q := by
  subst ξ
  change chartIntegral P m q = (-2 * I) * sumCharts (chosen j) m q
  rw [same_sum (chosen j) P m q]
  exact (sum_formula P m q).symm

/-- Uniform convergence of every local coefficient on each compact
subset of its chart, expressed for arbitrary filters. -/
def LocalUniform {D : Type d} (l : Filter D) (F : D → quadratic j)
    (q : quadratic j) : Prop :=
  ∀ (i : ι) (K : Set ℂ), IsCompact K → K ⊆ (j.e i).target →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ z ∈ K, ‖(F t).val i z - q.val i z‖ < ε

private def weightedCoeff (p : Cut j) (m : BeltramiRep j) : ℂ → ℂ :=
  (j.e p.i).target.indicator (fun z => p.c ((j.e p.i).symm z) * m.v p.i z)

private lemma weighted_integrable (p : Cut j) (m : BeltramiRep j) :
    Integrable (weightedCoeff p m) := by
  refine extension_integrable (j.e p.i) p.compact p.inside
    (fun z => p.c ((j.e p.i).symm z) * m.v p.i z) ?_ ?_
  · intro z hz hx
    rw [p.c_zero hx, zero_mul]
  · intro z hz
    exact (p.smoothC p.i z hz).mul (m.smooth p.i z hz)

/-- A uniform coefficient bound on the compact chart support gives
a pointwise majorant by δ times the absolute weighted Beltrami coefficient. -/
private lemma piece_bound (p : Cut j) (m : BeltramiRep j) (q r : quadratic j)
    {δ : ℝ} (h : ∀ z ∈ (j.e p.i) '' p.K, ‖q.val p.i z - r.val p.i z‖ < δ)
    (z : ℂ) :
    ‖plane q m p.i p.c z - plane r m p.i p.c z‖ ≤ δ * ‖weightedCoeff p m z‖ := by
  by_cases hz : z ∈ (j.e p.i).target
  · by_cases hx : (j.e p.i).symm z ∈ p.K
    · have hq := (h z ⟨_, hx, (j.e p.i).right_inv hz⟩).le
      have he : plane q m p.i p.c z - plane r m p.i p.c z =
          (q.val p.i z - r.val p.i z) * weightedCoeff p m z := by
        simp only [plane, weightedCoeff, Set.indicator_of_mem hz, density]
        ring
      rw [he, norm_mul]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    · simp [plane, weightedCoeff, hz, p.c_zero hx]
  · simp [plane, weightedCoeff, hz]

private lemma piece_limit (p : Cut j) (m : BeltramiRep j)
    {D : Type d} {l : Filter D} {F : D → quadratic j} {q : quadratic j}
    (h : LocalUniform l F q) :
    Tendsto (fun t => ∫ z, plane (F t) m p.i p.c z) l
      (𝓝 (∫ z, plane q m p.i p.c z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C : ℝ := ∫ z, ‖weightedCoeff p m z‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε hC1
  have hlt : δ * C < ε := by
    calc
      δ * C < δ * (C + 1) := mul_lt_mul_of_pos_left
        (lt_add_of_pos_right C zero_lt_one) hδ
      _ = ε := div_mul_cancel₀ _ hC1.ne'
  filter_upwards [h p.i _ (compact_image (j.e p.i) p.compact p.inside)
    (image_inside (j.e p.i) p.inside) δ hδ] with t ht
  rw [dist_eq_norm, ← integral_sub (piece_integrable (F t) m p) (piece_integrable q m p)]
  refine lt_of_le_of_lt ?_ hlt
  change _ ≤ δ * (∫ z, ‖weightedCoeff p m z‖)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((weighted_integrable p m).norm.const_mul δ)
  exact Eventually.of_forall (piece_bound p m (F t) q ht)

private lemma chart_limit [CompactSpace X] (P : AtlasPartition j A) (m : BeltramiRep j)
    {D : Type d} {l : Filter D} {F : D → quadratic j} {q : quadratic j}
    (h : LocalUniform l F q) :
    Tendsto (fun t => chartPair P m (F t)) l (𝓝 (chartPair P m q)) := by
  have hs (s : Finset A) :
      Tendsto (fun t => ∑ a ∈ s, ∫ z, plane (F t) m (P.p a).i (P.p a).c z) l
        (𝓝 (∑ a ∈ s, ∫ z, plane q m (P.p a).i (P.p a).c z)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (piece_limit (P.p a) m h).add ih
  have hc : Tendsto (fun _ : D => (-2 * I : ℂ)) l (𝓝 (-2 * I)) :=
    tendsto_const_nhds
  exact hc.mul (hs P.active)

/-- Coordinate and partition independence, descent under every smooth
infinitesimal coordinate change, complex linearity, and continuity of
q ↦ ∫Σ qμ. The two partitions can have unrelated indexing types and
chart assignments. The final assertion covers arbitrary convergent
filters in the topology of compact-open convergence of coefficients. -/
theorem coordinateIndependenceAndDescent [CompactSpace X] [T2Space X]
    (ξ : RealTangent j) (m : BeltramiRep j) (hm : classOf m = ξ) :
    (∀ n : BeltramiRep j, classOf n = ξ →
      ∀ (A : Type w) (P : AtlasPartition j A) (q : quadratic j),
        chartIntegral P n q = functional ξ q) ∧
    (∀ (A : Type w) (B : Type w') (P : AtlasPartition j A)
      (Q : AtlasPartition j B) (q : quadratic j),
        chartIntegral P m q = chartIntegral Q m q) ∧
    (∀ V : TangentField j, classOf (shift m V) = ξ ∧
      functional (classOf (shift m V)) = functional ξ ∧
      ∀ (A : Type w) (B : Type w') (P : AtlasPartition j A)
        (Q : AtlasPartition j B) (q : quadratic j),
          chartIntegral P (shift m V) q = chartIntegral Q m q) ∧
    (∀ (a b : ℂ) (q r : quadratic j),
      functional ξ (a • q + b • r) = a * functional ξ q + b * functional ξ r) ∧
    (∀ (D : Type d) (l : Filter D) (F : D → quadratic j) (q : quadratic j),
      LocalUniform l F q → Tendsto (fun t => functional ξ (F t)) l (𝓝 (functional ξ q))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn A P q
    exact formula ξ n hn P q
  · intro A B P Q q
    exact (formula ξ m hm P q).trans (formula ξ m hm Q q).symm
  · intro V
    have hV := (shift_class m V).trans hm
    refine ⟨hV, congrArg (fun a : RealTangent j => functional a) hV, ?_⟩
    intro A B P Q q
    exact (formula ξ (shift m V) hV P q).trans (formula ξ m hm Q q).symm
  · intro a b q r
    simp only [map_add, map_smul, smul_eq_mul]
  · intro D l F q h
    subst ξ
    exact chart_limit (chosen j) m h

end NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

end
