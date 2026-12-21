import NonlinearBKNMorphism.Analysis.Vanishing.VectorContinuity
import Batteries.Tactic.OpenPrivate

/-!
# The complex torsion pairing on smooth sections

The imaginary part of the pointwise pairing is one half of the traced
wedge of the Lee form with the differential of the half squared norm.
That differential is closed. Its contribution to the integral vanishes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu Bochner Coupling.Global MeasureTheory
open scoped RealInnerProductSpace Manifold ContDiff
open private lee_divergence from NonlinearBKNMorphism.Analysis.Vanishing.HermitianPrimitive

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {n : ℕ} [ChartedSpace E S]

local instance torsionReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

private theorem pair_im_aux (a b : ℝ) (z x y : W) :
    (inner ℂ ((2 : ℝ)⁻¹ • (x - I • y)) (((((a:ℂ) + (-1:ℝ) * I * b) / 2) : ℂ) • z)).im -
      (inner ℂ ((2 : ℝ)⁻¹ • (x + I • y)) (((((a:ℂ) + (1:ℝ) * I * b) / 2) : ℂ) • z)).im =
      (1/2 : ℝ) * (a * ⟪z,y⟫ - b * ⟪z,x⟫) := by
  rw [real_inner_comm y,real_inner_comm x,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  simp only [← IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹), Complex.coe_algebraMap,
    inner_smul_right, inner_smul_left,inner_sub_left,inner_add_left,conj_ofReal,conj_I,
    RCLike.re_to_complex]
  simp [div_eq_mul_inv]
  ring

local notation "c" => chartAt E
local notation "o" => (fun p : S => chartAt E p p)

variable (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)

/-- In a chart the covector is the real part of the covariant pairing. -/
def gradient (p : S) : E →L[ℝ] ℝ :=
  (innerSL ℝ ((R p).unitary u (o p))).comp
    (differential (R p).A ((R p).unitary u) (o p))

private def localNorm (p : S) (y : E) : ℝ := (1/2 : ℝ) * ‖(R p).unitary u y‖ ^ 2

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] [FiniteDimensional ℂ W]
    (hR : HolomorphicFrames R) (hu : SmoothSection R u)

local instance : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S
local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
local instance : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

include hR hu in
private theorem gradient_change (p q : S) (hp : p ∈ (c q).source) (v : E) :
    gradient R u p v = fderiv ℝ (localNorm R u q) (c q p) (D E E (c q) p v) := by
  obtain ⟨U,h₀,h₁⟩ := change_frame hR hu p q hp
  let y := c q p
  let w := D E E (c q) p v
  let a := (R q).unitary u
  have hn := ((smooth_unitary hR hu ((c q).map_source hp)).differentiableAt
    (by simp)).hasFDerivAt.norm_sq
  have hq := (R q).metric.atPoint (c q).open_target ((c q).map_source hp) w
  have hs : ⟪a y,(R q).A y w (a y)⟫ = 0 := by
    have he := hq.skew.self_of_nhds (a y) (a y)
    rw [real_inner_comm (a y)] at he
    change ⟪a y,component (R q).A w y (a y)⟫ = 0
    linarith
  have he : gradient R u p v = ⟪a y,differential (R q).A a y w⟫ := by
    change ⟪(R p).unitary u (o p),differential (R p).A ((R p).unitary u) (o p) v⟫ =
      ⟪(R q).unitary u (c q p),differential (R q).A ((R q).unitary u) (c q p) _⟫
    rw [h₀,h₁,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,U.inner_map_map]
  rw [he]
  change ⟪a y,fderiv ℝ a y w + (R q).A y w (a y)⟫ =
    fderiv ℝ (fun z => (1/2 : ℝ) * ‖a z‖ ^ 2) y w
  rw [inner_add_right,hs,add_zero,(hn.const_mul (1/2 : ℝ)).fderiv]
  simp only [two_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change _ = 1/2 * (⟪a y,fderiv ℝ a y w⟫ + ⟪a y,fderiv ℝ a y w⟫)
  ring
include hR hu in
private theorem plot_gradient (q : S) :
    plotOne (gradient R u) (c q).symm =ᶠ[𝓝 (o q)]
      fderiv ℝ (localNorm R u q) := by
  filter_upwards [(c q).open_target.mem_nhds ((c q).map_source (mem_chart_source E q))]
    with y hy
  have hs := (c q).map_target hy
  have he : c q ∘ (c q).symm =ᶠ[𝓝 y] id := by
    filter_upwards [(c q).open_target.mem_nhds hy] with z hz using (c q).right_inv hz
  have h₁ := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := q)).contMDiffAt
    ((c q).open_source.mem_nhds hs)
  have h₂ := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := q)).contMDiffAt
    ((c q).open_target.mem_nhds hy)
  have h₃ := mfderiv_comp y (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at h₃
  apply ContinuousLinearMap.ext
  intro v
  have hd : D E E (c q) ((c q).symm y) (D E E (c q).symm y v) = v :=
    DFunLike.congr_fun h₃.symm v
  change gradient R u ((c q).symm y) (D E E (c q).symm y v) = _
  rw [gradient_change R u hR hu _ _ hs,(c q).right_inv hy,hd]

include hR hu in
theorem gradient_primitive : PrimitiveOf (gradient R u) (0 : Subfibrations.TwoForm E S) := by
  have hm (p : S) : ContDiffAt ℝ ∞ (localNorm R u p) (o p) :=
    contDiffAt_const.mul ((smooth_unitary hR hu ((c p).map_source (mem_chart_source E p))).norm_sq ℂ)
  have hd (p : S) : ContDiffAt ℝ ∞ (plotOne (gradient R u) (c p).symm) (o p) :=
    ((hm p).fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq (plot_gradient R u hR hu p)
  have he : derivativeOne (gradient R u) = 0 := by
    funext p
    change val (derivativeOne (gradient R u)) p = 0
    apply two_ext
    intro v w
    rw [derivativeOne_apply _ _ ((hd p).differentiableAt (by simp)),
      (plot_gradient R u hR hu p).fderiv_eq,(hm p).isSymmSndFDerivAt (by simp) v w,sub_self]
    rfl
  rw [← he]
  apply primitiveOf_center
  exact hd

variable (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

def complexTorsionPair (p : S) : ℂ :=
  inner ℂ (torsion R u Ω hΩ p) ((R p).unitary u (o p))

theorem torsionPair_im (p : S) :
    (complexTorsionPair R u Ω hΩ p).im =
      (1/2 : ℝ) * leePairing Ω hΩ (gradient R u) p := by
  rw [complexTorsionPair,torsion,inner_sub_left,sub_im,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply, PiLp.inner_apply, im_sum, im_sum, ← Finset.sum_sub_distrib,
    leePairing,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Torsion.multiply,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,
    AddHom.coe_mk,WithLp.ofLp_toLp]
  rw [Frame.lambdaType_eq _ _ (-1) (by norm_num),Frame.lambdaType_eq _ _ 1 (by norm_num)]
  exact pair_im_aux _ _ _ _ _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

local notation "vol" => wedgeVolume Ω hΩ

private theorem lee_integrable {η : S → E →L[ℝ] ℝ} {α : Subfibrations.TwoForm E S}
    (he : PrimitiveOf η α) :
    Integrable (leePairing Ω hΩ η) (vol) := by
  rw [wedgeVolume_eq_metric hΩ]
  let _ := (baseMetric Ω hΩ).locallyFinite (Module.finBasis ℝ E) (Module.finrank ℂ E)
  have hi := (lee_divergence Ω hΩ η he).stokes.1
  have hc : Subfibrations.SmoothTwo α := ExactTwo.smooth ⟨η,he⟩
  simpa only [Pi.sub_def,add_sub_cancel_left] using hi.sub
    ((continuous_two_trace Ω hΩ hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

include hR hu in
theorem complex_pairing (hn : 0 < Module.finrank ℂ E) :
    (∫ p, complexTorsionPair R u Ω hΩ p ∂vol) =
      ((∫ p, torsionPair R u Ω hΩ p ∂vol : ℝ) : ℂ) := by
  have h₀ : PrimitiveOf (gradient R u) 0 := gradient_primitive R u hR hu
  have hr : Integrable (fun p => (complexTorsionPair R u Ω hΩ p).re) (vol) := by
    change Integrable (fun p => torsionPair R u Ω hΩ p) _
    simp_rw [torsionPair_eq]
    exact (lee_integrable Ω hΩ (section_primitive hR hu)).const_mul _
  have hi : Integrable (fun p => (complexTorsionPair R u Ω hΩ p).im) (vol) := by
    simp_rw [torsionPair_im]
    exact (lee_integrable Ω hΩ h₀).const_mul _
  have hh : Integrable (complexTorsionPair R u Ω hΩ) (vol) := by
    apply ((hr.ofReal (𝕜 := ℂ)).add ((hi.ofReal (𝕜 := ℂ)).mul_const I)).congr
    exact Eventually.of_forall fun p => re_add_im _
  apply Complex.ext
  · rw [ofReal_re]
    exact (integral_re hh).symm
  rw [ofReal_im]
  refine (integral_im hh).symm.trans ?_
  change (∫ p, (complexTorsionPair R u Ω hΩ p).im ∂vol) = 0
  simp_rw [torsionPair_im]
  rw [integral_const_mul]
  have h := degree_of_primitive Ω hΩ (gradient R u) h₀ hn
  have hz : twoDegree Ω hΩ (0 : Subfibrations.TwoForm E S) = 0 := by
    rw [twoDegree_eq_integral Ω hΩ hn]
    have hval (s : S) : contraction (unitaryFrame Ω hΩ s)
        (fun v w => val (0 : Subfibrations.TwoForm E S) s ![v,w]) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    simp only [hval,zero_div,integral_zero]
  rw [hz,mul_zero] at h
  linarith

include hR hu in
/-- The full complex L² form of Remark 3.4 and the interpretation of the
torsion integral through the exterior degree of the pulled-back form. -/
theorem linear_bkn_complex (hn : 0 < Module.finrank ℂ E) :
    ((∫ p, barSq R u Ω hΩ p ∂vol : ℝ) : ℂ) =
      ((∫ p, primeSq R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, curvaturePair R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (∫ p, complexTorsionPair R u Ω hΩ p ∂vol) ∧
    (∫ p, complexTorsionPair R u Ω hΩ p ∂vol) =
      -((Module.finrank ℂ E : ℂ)/2) * (twoDegree Ω hΩ (derivativeOne (sectionCurrent R u)) : ℂ) := by
  rw [complex_pairing R u hR hu Ω hΩ hn]
  obtain ⟨h₁,h₂⟩ := linear_bkn R u Ω hΩ hR hu hn
  constructor
  · rw [h₁]
    push_cast
    rfl
  · rw [h₂]
    push_cast
    rfl

end NonlinearBKNMorphism.Vanishing.Vector
