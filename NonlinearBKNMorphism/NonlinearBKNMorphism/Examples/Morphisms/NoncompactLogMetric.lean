import NonlinearBKNMorphism.Examples.Morphisms.NoncompactHarmonicExample

/-!
# The logarithmic product metric in Example 6.13

In flat coordinates write the fiber variable as z. The harmonic reduction
gives the unitary coordinate ξ = exp(-φ) z. Both logarithmic area forms
descend. They are Kähler for the respective complex structures. There is
an explicit failure of type (1,1) if the flat expression is used with the
complex structure induced by the metric connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Graphs Graphs.Hamiltonian
open Coupling.Global Bochner Subfibrations
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

attribute [local instance] chartsModule chartsTower

namespace LogMetric

local notation "E" => ℂ × ℂ
local notation "R" => 𝓘(ℝ,ℂ × ℂ)

/-- The area induced by dz/z. Only values away from zero are used. -/
def logArea (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  Examples.Square.areaForm.compContinuousLinearMap (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)

theorem logArea_apply (z v w : ℂ) : logArea z ![v,w] = area (v / z) (w / z) := by
  let d := z⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have he : d ∘ ![v,w] = ![v / z,w / z] := by
    funext i
    fin_cases i <;> simp [d, div_eq_mul_inv, mul_comm]
  rw [logArea, ContinuousAlternatingMap.compContinuousLinearMap_apply, he]
  exact Examples.Square.areaForm_apply _ _

private theorem logArea_smooth {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ logArea z := by
  have hd : ContDiffAt ℝ ∞ (fun t : ℂ => t⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (contDiffAt_id.inv hz).smul contDiffAt_const
  have hm := (contMDiffAt_iff_contDiffAt.mpr hd).compContinuousLinearMapCLM
    (ι := Fin 2) (F₃ := ℝ)
  exact contMDiffAt_iff_contDiffAt.mp
    (hm.clm_apply (contMDiffAt_const (c := Examples.Square.areaForm)))

private theorem logArea_closed (z : ℂ) : extDeriv logArea z = 0 := by
  apply ContinuousAlternatingMap.ext
  intro a
  apply (extDeriv logArea z).toAlternatingMap.map_linearDependent
  intro h
  have hle := h.fintype_card_le_finrank
  simp [Complex.finrank_real_complex] at hle

/-- The logarithmic differential df/f evaluated on a real tangent vector. -/
def dlog (f : E → ℂ) (p v : E) := fderiv ℝ f p v / f p

theorem dlog_flat (p v : E) : dlog Prod.snd p v = v.2 / p.2 := by
  rw [dlog, hasFDerivAt_snd.fderiv]
  rfl

theorem dlog_unitary (q : ℝ) (p v : E) :
    dlog (Metric.unitary q) p v = Metric.vertical q p v / p.2 := by
  rw [dlog, Metric.unitary_deriv, Metric.unitary, real_smul, real_smul]
  exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr (Metric.factor_pos q _).ne')

/-- In a flat chart the correction to dz/z is exactly -dφ. -/
theorem dlog_unitary_correction (q : ℝ) (p v : E) (hz : p.2 ≠ 0) :
    dlog (Metric.unitary q) p v =
      dlog Prod.snd p v - (fderiv ℝ (potential q) p.1 v.1 : ℂ) := by
  rw [dlog_unitary, dlog_flat, Metric.potential_deriv]
  change (v.2 - (Metric.rate q v.1 : ℂ) * p.2) / p.2 = _
  rw [sub_div, mul_div_cancel_right₀ _ hz]

variable {q : ℝ}

def Invariant (q : ℝ) (f : E → ℂ) : Prop :=
  ∀ (m n : ℤ) (p v : E), dlog f (Metric.shift q m n p) (fderiv ℝ (Metric.shift q m n) p v) =
    dlog f p v

theorem flat_invariant (h₀ : 0 < q) : Invariant q Prod.snd := by
  intro m n p v
  rw [dlog_flat, dlog_flat, Metric.shift_deriv]
  change ((q ^ m) • v.2) / ((q ^ m) • p.2) = _
  rw [real_smul, real_smul]
  exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr (zpow_pos h₀ m).ne')

theorem unitary_invariant (h₀ : 0 < q) : Invariant q (Metric.unitary q) := by
  intro m n p v
  have hs : DifferentiableAt ℝ (Metric.shift q m n) p := by unfold Metric.shift; fun_prop
  have hu := (Metric.unitary_smooth q).differentiable (by simp) (Metric.shift q m n p)
  have he := fderiv_comp p (g := Metric.unitary q) hu hs
  rw [show Metric.unitary q ∘ Metric.shift q m n = Metric.unitary q from
    funext (Metric.unitary_shift h₀ m n)] at he
  rw [dlog, dlog, Metric.unitary_shift h₀, he, ContinuousLinearMap.comp_apply]

variable (q) (h₀ : 0 < q) (h₁ : q < 1)
local notation "X" => Source q h₀ h₁

def fiberForm (f : E → ℂ) : Subfibrations.TwoForm E X := fun x =>
  let p := chartAt E x x
  (logArea (f p)).compContinuousLinearMap (fderiv ℝ f p)

theorem fiberForm_apply (f : E → ℂ) (x : X) (v w : E) :
    fiberForm q h₀ h₁ f x ![v,w] =
      area (dlog f (chartAt E x x) v) (dlog f (chartAt E x x) w) := by
  let d := fderiv ℝ f (chartAt E x x)
  have he : d ∘ ![v,w] = ![d v,d w] := by funext i; fin_cases i <;> rfl
  change ((logArea (f (chartAt E x x))).compContinuousLinearMap d) ![v,w] = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, he, logArea_apply]
  rfl

/-- Independence of the chosen sheet, using its actual tangent map. -/
theorem fiberForm_chart {f : E → ℂ} (hi : Invariant q f)
    (a : ℂ) (x : X) (hx : x ∈ (chart q h₀ h₁ a).source) :
    let c := chart q h₀ h₁ a
    (logArea (f (c x))).compContinuousLinearMap
      ((fderiv ℝ f (c x)).comp (show E →L[ℝ] E from mfderiv R R c x)) =
      fiberForm q h₀ h₁ f x := by
  dsimp only
  obtain ⟨m,n,he,hd⟩ := frame_shift q h₀ h₁ a x hx
  rw [he,hd]
  apply two_ext
  intro v w
  let p := chartAt E x x
  let d := (fderiv ℝ f (Metric.shift q m n p)).comp (fderiv ℝ (Metric.shift q m n) p)
  have h : d ∘ ![v,w] = ![d v,d w] := by funext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h, logArea_apply]
  exact (congrArg₂ area (hi m n p v) (hi m n p w)).trans (fiberForm_apply q h₀ h₁ f x v w).symm

private theorem plot_log_regular {f : E → ℂ} (hi : Invariant q f)
    (hs : ContDiff ℝ ∞ f) (hn : ∀ p : E, p.2 ≠ 0 → f p ≠ 0)
    {n : ℕ} {p : (Fin n → ℝ) → X} {z : Fin n → ℝ}
    {S : Set (Fin n → ℝ)} (ho : IsOpen S) (hz : z ∈ S)
    (hp : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) R ∞ p S) :
    ContDiffAt ℝ ∞ (onPlot (fiberForm q h₀ h₁ f) p) z ∧
      extDeriv (onPlot (fiberForm q h₀ h₁ f) p) z = 0 := by
  let a := center (projection q h₀ h₁ (p z))
  let c := chartAt E (p z)
  let g := c ∘ p
  let k := f ∘ g
  have h : ContMDiffOn R R ∞ c c.source := contMDiffOn_chart
  have hc : p z ∈ c.source := mem_chart_source _ _
  have hpz := hp.contMDiffAt (ho.mem_nhds hz)
  have hg : ContDiffAt ℝ ∞ g z := contMDiffAt_iff_contDiffAt.mp
    ((h.contMDiffAt (c.open_source.mem_nhds hc)).comp z hpz)
  have hk : ContDiffAt ℝ ∞ k z := hs.contDiffAt.comp z hg
  have ha : ContDiffAt ℝ ∞ logArea (k z) :=
    logArea_smooth (hn (g z) (zAt_ne q h₀ h₁ (p z)))
  have he : onPlot (fiberForm q h₀ h₁ f) p =ᶠ[𝓝 z]
      fun t => (logArea (k t)).compContinuousLinearMap (fderiv ℝ k t) := by
    filter_upwards [ho.eventually_mem hz,hpz.continuousAt.eventually
      (c.open_source.eventually_mem hc)] with t ht hct
    have he₁ : (logArea (k t)).compContinuousLinearMap
        ((fderiv ℝ f (g t)).comp (show E →L[ℝ] E from mfderiv R R c (p t))) =
        fiberForm q h₀ h₁ f (p t) :=
      fiberForm_chart q h₀ h₁ hi a _ hct
    have hct' := h.contMDiffAt (c.open_source.mem_nhds hct)
    have hpt := hp.contMDiffAt (ho.mem_nhds ht)
    have he₂ := mfderiv_comp t (hct'.mdifferentiableAt (by simp))
      (hpt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he₂
    have he₃ : fderiv ℝ g t =
        (show E →L[ℝ] E from mfderiv R R c (p t)).comp
          (show (Fin n → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ,Fin n → ℝ) R p t) := he₂
    have hgt : ContDiffAt ℝ ∞ g t := contMDiffAt_iff_contDiffAt.mp (hct'.comp t hpt)
    have he₄ : fderiv ℝ k t = (fderiv ℝ f (g t)).comp (fderiv ℝ g t) :=
      fderiv_comp t (hs.differentiable (by simp) _) (hgt.differentiableAt (by simp))
    change (fiberForm q h₀ h₁ f (p t)).compContinuousLinearMap
      (show (Fin n → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ,Fin n → ℝ) R p t) = _
    rw [← he₁, he₄, he₃]
    rfl
  constructor
  · have hd := (contMDiffAt_iff_contDiffAt.mpr (hk.fderiv_right (m := ∞) (by simp)))
      |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
    have hΩ := contMDiffAt_iff_contDiffAt.mpr (ha.comp z hk)
    exact (contMDiffAt_iff_contDiffAt.mp (hd.clm_apply hΩ)).congr_of_eventuallyEq he
  · rw [he.extDeriv_eq, extDeriv_pullback (ha.differentiableAt (by simp)) hk
      (by simp [minSmoothness]; infer_instance), logArea_closed]
    exact ContinuousAlternatingMap.ext fun _ => rfl

/-- Add the square torus area to the logarithmic area of a fiber coordinate. -/
def productForm (f : E → ℂ) : Subfibrations.TwoForm E X :=
  pullTwo E (projection q h₀ h₁) baseArea + fiberForm q h₀ h₁ f

theorem productForm_apply (f : E → ℂ) (x : X) (v w : E) :
    productForm q h₀ h₁ f x ![v,w] =
      area v.1 w.1 + area (dlog f (chartAt E x x) v) (dlog f (chartAt E x x) w) := by
  change pullTwo E (projection q h₀ h₁) baseArea x ![v,w] + fiberForm q h₀ h₁ f x ![v,w] = _
  refine congrArg₂ (· + ·) ?_ (fiberForm_apply q h₀ h₁ f x v w)
  erw [pullTwo_apply]
  erw [projection_derivative q h₀ h₁ ℝ x v,projection_derivative q h₀ h₁ ℝ x w]
  exact Examples.Square.areaForm_apply v.1 w.1

theorem productForm_regular {f : E → ℂ} (hi : Invariant q f)
    (hs : ContDiff ℝ ∞ f) (hn : ∀ p : E, p.2 ≠ 0 → f p ≠ 0) :
    SmoothTwo (productForm q h₀ h₁ f) ∧ ClosedTwo (productForm q h₀ h₁ f) := by
  have ha : SmoothTwo (pullTwo E (projection q h₀ h₁) baseArea) :=
    SmoothTwo.pull (projection_smooth q h₀ h₁ ℝ) baseArea_regular.1
  have hb : ClosedTwo (pullTwo E (projection q h₀ h₁) baseArea) :=
    ClosedTwo.pull (projection_smooth q h₀ h₁ ℝ) baseArea_regular.2
  have hc : SmoothTwo (fiberForm q h₀ h₁ f) :=
    fun _ _ ho hp _ hz => (plot_log_regular q h₀ h₁ hi hs hn ho hz hp).1.contDiffWithinAt
  have hd : ClosedTwo (fiberForm q h₀ h₁ f) :=
    fun _ _ ho hp _ hz => (plot_log_regular q h₀ h₁ hi hs hn ho hz hp).2
  unfold productForm
  rw [← one_smul ℝ (fiberForm q h₀ h₁ f)]
  exact ⟨ha.addScaled hc 1, hb.addScaled hd ha hc 1⟩

/-- The formula written using the flat coordinate z. -/
def flatForm := productForm q h₀ h₁ Prod.snd

/-- Replacing z by the unitary coordinate ξ = exp(-φ) z. -/
def higgsForm := productForm q h₀ h₁ (Metric.unitary q)

theorem flatForm_apply (x : X) (v w : E) :
    flatForm q h₀ h₁ x ![v,w] =
      area v.1 w.1 + area (v.2 / zAt q h₀ h₁ x) (w.2 / zAt q h₀ h₁ x) := by
  unfold flatForm
  rw [productForm_apply, dlog_flat, dlog_flat]
  rfl

theorem higgsForm_apply (x : X) (v w : E) :
    let p := chartAt E x x
    higgsForm q h₀ h₁ x ![v,w] =
      area v.1 w.1 + area (Metric.vertical q p v / p.2) (Metric.vertical q p w / p.2) := by
  unfold higgsForm
  rw [productForm_apply, dlog_unitary, dlog_unitary]

private theorem area_I (a b : ℂ) : area (I*a) (I*b) = area a b := by
  simp [area]
  ring

private theorem positive_sum (a b : ℂ) (h : a = 0 → b ≠ 0) :
    0 < area a (I*a) + area b (I*b) := by
  have hp (v : ℂ) (hv : v ≠ 0) : 0 < area v (I*v) := by
    have hpos := Examples.Square.positive_area v hv
    rw [Examples.Square.areaForm_apply] at hpos
    exact hpos
  by_cases ha : a = 0
  · simpa [ha,area] using hp b (h ha)
  by_cases hb : b = 0
  · simpa [hb,area] using hp a ha
  exact add_pos (hp a ha) (hp b hb)

/-- The logarithmic product form is Kähler in the original flat atlas. -/
theorem flat_kahler :
    SmoothTwo (flatForm q h₀ h₁) ∧ ClosedTwo (flatForm q h₀ h₁) ∧
    (∀ (x : X) (v w : E), flatForm q h₀ h₁ x ![I • v, I • w] = flatForm q h₀ h₁ x ![v,w]) ∧
    ∀ (x : X) (v : E), v ≠ 0 → 0 < flatForm q h₀ h₁ x ![v, I • v] := by
  obtain ⟨hs,hc⟩ := productForm_regular q h₀ h₁ (flat_invariant h₀) contDiff_snd
    (fun _ h => h)
  refine ⟨hs,hc,?_,?_⟩
  · intro x v w
    erw [flatForm_apply,flatForm_apply]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_div_assoc,area_I]
  · intro x v hv
    erw [flatForm_apply]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_div_assoc]
    exact positive_sum _ _ fun h =>
      div_ne_zero (fun he => hv (Prod.ext h he)) (zAt_ne q h₀ h₁ x)

/-- A mixed horizontal and vertical pair distinguishes the two complex structures. -/
theorem flat_pair (x : X) :
    let J := (metricJ q h₀ h₁).J x
    let v : E := (1,0)
    let t : E := (0,I * zAt q h₀ h₁ x)
    flatForm q h₀ h₁ x ![v,t] = 0 ∧ flatForm q h₀ h₁ x ![J v,J t] = -Real.log q := by
  let p := chartAt E x x
  let z := zAt q h₀ h₁ x
  have hz : z ≠ 0 := zAt_ne q h₀ h₁ x
  have hv : Metric.J q p (1,0) = (I,(-I * (Real.log q : ℂ)) * z) := by
    change Metric.J q p (1,0) = (I,(-I * (Real.log q : ℂ)) * p.2)
    simp [Metric.J,Metric.vertical,Metric.H,Metric.rate,HarmonicMetric.RankOne.coeff]
    ring
  have ht : Metric.J q p (0,I*z) = (0,(-1 : ℂ) * z) := by
    simp [Metric.J,Metric.vertical,Metric.H,Metric.rate,HarmonicMetric.RankOne.coeff,← mul_assoc]
  constructor
  · erw [flatForm_apply]
    simp [area]
  · change flatForm q h₀ h₁ x ![Metric.J q p (1,0),Metric.J q p (0,I*z)] = _
    rw [hv,ht,flatForm_apply]
    change area I 0 + area ((-I * (Real.log q : ℂ)) * z / z) ((-1 : ℂ) * z / z) = _
    rw [mul_div_cancel_right₀ _ hz, mul_div_cancel_right₀ _ hz]
    simp [area]

theorem flat_not_higgs_type (x : X) :
    ¬ ∀ (v w : E), flatForm q h₀ h₁ x ![(metricJ q h₀ h₁).J x v,(metricJ q h₀ h₁).J x w] =
      flatForm q h₀ h₁ x ![v,w] := by
  intro h
  obtain ⟨ha,hb⟩ := flat_pair q h₀ h₁ x
  exact (neg_pos.mpr (Real.log_neg h₀ h₁)).ne' (hb.symm.trans ((h _ _).trans ha))

private theorem higgs_type (x : X) (v w : E) :
    let p := chartAt E x x
    higgsForm q h₀ h₁ x ![Metric.J q p v, Metric.J q p w] =
      higgsForm q h₀ h₁ x ![v,w] := by
  dsimp only
  rw [higgsForm_apply, higgsForm_apply, Metric.vertical_J, Metric.vertical_J,
    mul_div_assoc, mul_div_assoc, area_I]
  exact congrArg (· + _) (area_I v.1 w.1)

/-- In the Higgs complex structure the logarithmic form in the unitary
coordinate ξ has the required type, positivity and closedness. -/
theorem higgs_kahler :
    SmoothTwo (higgsForm q h₀ h₁) ∧ ClosedTwo (higgsForm q h₀ h₁) ∧
    TypeEleven (metricJ q h₀ h₁) (higgsForm q h₀ h₁) ∧
    ∀ (x : X) (v : E), v ≠ 0 → 0 < higgsForm q h₀ h₁ x ![v,(metricJ q h₀ h₁).J x v] := by
  obtain ⟨hs,hc⟩ := productForm_regular q h₀ h₁ (unitary_invariant h₀)
    (Metric.unitary_smooth q) (fun p => Metric.unitary_nonzero q p.1 p.2)
  refine ⟨hs,hc,?_,?_⟩
  · exact fun x v w => higgs_type q h₀ h₁ x v w
  · intro x v hv
    let p := chartAt E x x
    change 0 < higgsForm q h₀ h₁ x ![v,Metric.J q p v]
    rw [higgsForm_apply, Metric.vertical_J, mul_div_assoc]
    apply positive_sum v.1 (Metric.vertical q p v / p.2)
    intro h
    apply div_ne_zero _ (zAt_ne q h₀ h₁ x)
    rw [show v = (0,v.2) from Prod.ext h rfl, Metric.vertical_zero]
    exact fun he => hv (Prod.ext h he)

theorem higgs_power_closed (m : ℕ) : ClosedPowerOn (higgsForm q h₀ h₁) m :=
  closedPowerOn_of_closed (higgs_kahler q h₀ h₁).1 (higgs_kahler q h₀ h₁).2.1 m

end LogMetric
end NonlinearBKNMorphism.GraphDegree.Noncompact
