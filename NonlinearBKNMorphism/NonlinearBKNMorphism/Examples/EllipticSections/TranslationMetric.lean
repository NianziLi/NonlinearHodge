import NonlinearBKNMorphism.Examples.EllipticSections.TranslationBundle
import NonlinearBKNMorphism.Geometry.Correspondence.MetricGraph
import NonlinearBKNMorphism.Geometry.Correspondence.FrameTrace

/-!
# Intrinsic degree of the product shear

The metric of Example 6.12 is diagonal with entries λ and 1. On a
unitary source frame we evaluate the two ambient traces and the
tangential correction of Definition 6.9. The result is independent of
the frame and agrees with the exterior integral on the product torus.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square
namespace Shear

open Complex MeasureTheory Graphs
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff ComplexConjugate

local notation "C" => 𝓘(ℂ, ℂ)
local notation "X" => (Torus × Torus)
local notation "E" => (ℂ × ℂ)
local notation "TV" => (verticalSpace ℂ ℂ ellipticBundle.f)
local notation "TX" => (RealT ℂ ℂ)

def baseCoord (x : X) : TX x →ₗ[ℝ] ℂ := LinearMap.fst ℝ ℂ ℂ
def fiberCoord (x : X) : TX x →ₗ[ℝ] ℂ := LinearMap.snd ℝ ℂ ℂ
def lineCoord (x : X) : TV x →ₗ[ℝ] ℂ := (fiberCoord x).comp (TV x).subtype

theorem line_injective (x : X) : Function.Injective (lineCoord x) := by
  intro a b h
  have ha : (coords a.val).1 = 0 := (projection x _).symm.trans a.property
  have hb : (coords b.val).1 = 0 := (projection x _).symm.trans b.property
  exact Subtype.ext (Prod.ext (ha.trans hb.symm) h)

def pairing {A : Type*} [AddCommGroup A] [Module ℝ A] (f : A →ₗ[ℝ] ℂ) : A →ₗ[ℝ] A →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun a b => conj (f a) * f b) (by intros; simp [add_mul])
    (by intros; simp [real_smul,mul_assoc]) (by intros; simp [mul_add])
    (by intros; simp [real_smul]; ring)

theorem pairing_re {A : Type*} [AddCommGroup A] [Module ℝ A] (f : A →ₗ[ℝ] ℂ) (a : A) :
    (pairing f a a).re = ‖f a‖ ^ 2 := by
  change (conj (f a) * f a).re = _
  simp [Complex.sq_norm,Complex.normSq_apply]

theorem pairing_symm {A : Type*} [AddCommGroup A] [Module ℝ A] (f : A →ₗ[ℝ] ℂ) (a b : A) :
    pairing f a b = star (pairing f b a) := by
  change conj (f a) * f b = conj (conj (f b) * f a)
  rw [map_mul,starRingEnd_self_apply,mul_comm]

def lineMetric (x : X) : Hermitian _ (ellipticBundle.J x) where
  form := pairing (lineCoord x)
  linear_I a b := by
    change conj (lineCoord x a) * (I * lineCoord x b) = I * (conj (lineCoord x a) * lineCoord x b)
    ring
  symm a b := pairing_symm _ a b
  pos a ha := by
    have hn : lineCoord x a ≠ 0 := fun h => ha (line_injective x (h.trans (map_zero _).symm))
    rw [pairing_re]
    positivity

def sourceMetric {l : ℝ} (hl : 0 < l) (x : X) : Hermitian _ (productJ.J x) where
  form := pairing (fiberCoord x) + l • pairing (baseCoord x)
  linear_I a b := by
    change conj (fiberCoord x a) * (I * fiberCoord x b) +
      l • (conj (baseCoord x a) * (I * baseCoord x b)) =
      I * (conj (fiberCoord x a) * fiberCoord x b + l • (conj (baseCoord x a) * baseCoord x b))
    simp only [real_smul]
    ring
  symm a b := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,star_add,star_smul,star_trivial]
    rw [pairing_symm _ a b,pairing_symm _ a b]
  pos a ha := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,add_re,smul_re,smul_eq_mul,pairing_re]
    by_cases h : baseCoord x a = 0
    · have hn : fiberCoord x a ≠ 0 := fun k => ha (Prod.ext h k)
      positivity
    · positivity

def productMetric {l : ℝ} (hl : 0 < l) : GraphMetric ellipticBundle ellipticBundle productJ :=
  ⟨sourceMetric hl,lineMetric,lineMetric⟩

def fiberForm (x : X) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => ((pairing (fiberCoord x)) a b).im)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem fiberForm_eq (x : X) (v w : TX x) :
    fiberForm x v w = area (fiberCoord x v) (fiberCoord x w) := by
  change (conj (fiberCoord x v) * fiberCoord x w).im = _
  simp [area,sub_eq_add_neg]

theorem sourceMetric_im {l : ℝ} (hl : 0 < l) (x : X) (v w : TX x) :
    ((sourceMetric hl x).form v w).im = sourceForm l (coords v) (coords w) := by
  change (conj (coords v).2 * (coords w).2 + l • (conj (coords v).1 * (coords w).1)).im = _
  simp [sourceForm,area,sub_eq_add_neg]

def evaluation (x : X) (a : ℂ) : TX x →ₗ[ℝ] ℂ := fiberCoord x + a • baseCoord x

theorem evaluation_J (x : X) (a : ℂ) (v : TX x) :
    evaluation x a (productJ.J x v) = I * evaluation x a v := by
  change I * fiberCoord x v + a * (I * baseCoord x v) = I * (fiberCoord x v + a * baseCoord x v)
  ring

variable {l : ℝ} (hl : 0 < l)

def dual (l : ℝ) (x : X) (a : ℂ) : TX x := (conj a / l,1)

theorem dual_pair (x : X) (a : ℂ) (v : TX x) :
    ((productMetric hl).source x).form v (dual l x a) = conj (evaluation x a v) := by
  change conj (fiberCoord x v) * 1 + l • (conj (baseCoord x v) * (conj a / l)) =
    conj (fiberCoord x v + a * baseCoord x v)
  rw [map_add,map_mul,mul_one,real_smul]
  have hn : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp

theorem dual_eval (x : X) (a : ℂ) :
    (evaluation x a (dual l x a)).re = 1 + ‖a‖ ^ 2 / l := by
  change ((1 : ℂ) + a * (conj a / l)).re = _
  rw [← mul_div_assoc,mul_conj,← Complex.sq_norm]
  simp [-ofReal_pow]

variable {ψ : Torus → Torus} {hψ : MDifferentiable C C ψ}
    {U : X → Type*} {n : ℕ}
    [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace ℂ (U x)]
    (D : GraphChart (morphism hψ) productJ U n)
    (hD : D.IsUnitaryFor (productMetric hl))

include hD in
/-- Parseval in the metric with diagonal entries λ and 1. -/
theorem trace_eval (x : X) (a : ℂ) :
    ∑ i, ‖evaluation x a (D.frame x i)‖ ^ 2 = 1 + ‖a‖ ^ 2 / l := by
  have h := congrArg (Complex.reCLM.toLinearMap.comp (evaluation x a))
    (D.real_expansion hD x (dual l x a))
  rw [Fintype.sum_sum_type] at h
  simp only [map_add,map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,Complex.reCLM_apply,dual_pair hl,conj_re,
    GraphChart.realFrame,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,evaluation_J,
    I_mul_re,neg_mul_neg,dual_eval] at h
  simp only [Complex.sq_norm,Complex.normSq_apply,Finset.sum_add_distrib]
  simpa only [Complex.sq_norm,Complex.normSq_apply] using h

theorem derivative_eval {a b : ℂ} (e : ∀ z : ℂ, ψ (π z) = π (z * a + b))
    (x : X) (v : TX x) :
    fiberCoord _ ((morphism hψ).d x v) = evaluation x a v := by
  change (totalDerivative ψ x (coords v)).2 = (coords v).2 + a * (coords v).1
  have q : totalDerivative ψ x (coords v) = ((coords v).1,(coords v).2 + (coords v).1 * a) :=
    derivative_translate e x _
  rw [q,mul_comm]

theorem vertical_eval (x : X) (v : TV x) :
    lineCoord _ ((morphism hψ).dv x v) = lineCoord x v := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  have hv : baseCoord x v.val = 0 := (projection x _).symm.trans v.property
  change fiberCoord _ ((morphism hψ).d x v.val) = fiberCoord x v.val
  rw [derivative_eval e]
  simp [evaluation,hv]

def line (x : X) (z : ℂ) : TV x := ⟨(0,z),projection x _⟩

abbrev diagonal (hψ : MDifferentiable C C ψ) (x : X) (z : ℂ) :=
  (line x z, line ((morphism hψ).map x) z)

include hD in
theorem inner_formula (x : X) (p q : TV x × TV ((morphism hψ).map x)) :
    inner ℂ (D.identify x p) (D.identify x q) =
      conj (lineCoord x p.1) * lineCoord x q.1 + conj (lineCoord _ p.2) * lineCoord _ q.2 :=
  hD.isometric x p q

theorem line_apply (x : X) (z : ℂ) : lineCoord x (line x z) = z := rfl

private theorem inner_cancel (u v w : ℂ) :
    conj u * w + conj v * w - (conj ((u+v)/2) * w + conj ((u+v)/2) * w) = 0 := by
  rw [map_div₀,map_add,map_ofNat]
  ring

theorem identified_mem (x : X) (p : TV x × TV ((morphism hψ).map x)) :
    D.identify x p ∈ D.tangent x ↔ lineCoord _ p.2 = lineCoord x p.1 := by
  rw [D.image,LinearMap.mem_graph_iff,← (line_injective ((morphism hψ).map x)).eq_iff,
    vertical_eval]

def foot (hψ : MDifferentiable C C ψ) (x : X) (p : TV x × TV ((morphism hψ).map x)) :=
  diagonal hψ x ((lineCoord x p.1 + lineCoord _ p.2)/2)

include hD in
theorem orthogonal (x : X) (p q : TV x × TV ((morphism hψ).map x))
    (hq : D.identify x q ∈ D.tangent x) :
    inner ℂ (D.identify x p - D.identify x (foot hψ x p)) (D.identify x q) = 0 := by
  rw [inner_sub_left,inner_formula hl D hD,inner_formula hl D hD,(identified_mem D x q).mp hq]
  exact inner_cancel _ _ _

private theorem projection_formula {A V : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {W : Submodule ℂ V}
    [W.HasOrthogonalProjection] (e : A ≃ₗ[ℝ] V) (p r : A) (hr : e r ∈ W)
    (ho : ∀ q, e q ∈ W → inner ℂ (e p - e r) (e q) = 0) :
    W.starProjection (e p) = e r := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hr
  intro w hw
  obtain ⟨q,rfl⟩ := e.surjective w
  exact ho q hw

theorem foot_mem (x : X) (p : TV x × TV ((morphism hψ).map x)) :
    D.identify x (foot hψ x p) ∈ D.tangent x := by
  let z := (lineCoord x p.1 + lineCoord _ p.2)/2
  exact (identified_mem D x _).mpr
    ((line_apply ((morphism hψ).map x) z).trans (line_apply x z).symm)

include hD in
theorem diagonal_projection [∀ x, (D.tangent x).HasOrthogonalProjection]
    (x : X) (p : TV x × TV ((morphism hψ).map x)) :
    (D.tangent x).starProjection (D.identify x p) =
      D.identify x (diagonal hψ x ((lineCoord x p.1 + lineCoord _ p.2) / 2)) := by
  exact projection_formula (D.identify x) p (foot hψ x p) (foot_mem D x p)
    (orthogonal hl D hD x p)

include hD in
theorem diagonal_norm (x : X) (z : ℂ) :
    ‖D.identify x (diagonal hψ x z)‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_formula hl D hD]
  simp only [line_apply]
  change (conj z * z + conj z * z).re = _
  simp [Complex.sq_norm,Complex.normSq_apply,two_mul]

local notation "H₀" => productConnection
local notation "Θ₀" => productTensor

theorem graph_first (x : X) (v : TX x) :
    lineCoord x ((morphism hψ).graphDu H₀ H₀ x v).1 = fiberCoord x v := by
  change fiberCoord x v - 0 = fiberCoord x v
  rw [sub_zero]

theorem graph_second (x : X) (v : TX x) :
    lineCoord _ ((morphism hψ).graphDu H₀ H₀ x v).2 =
      fiberCoord _ ((morphism hψ).d x v) := by
  change fiberCoord _ ((morphism hψ).d x v) - 0 = _
  rw [sub_zero]

theorem graph_J (x : X) (v : TX x) :
    D.identify x ((morphism hψ).graphDu H₀ H₀ x (productJ.J x v)) =
      I • D.identify x ((morphism hψ).graphDu H₀ H₀ x v) := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  rw [← D.complex x ((morphism hψ).graphDu H₀ H₀ x v).1
    ((morphism hψ).graphDu H₀ H₀ x v).2]
  apply congrArg (D.identify x)
  apply Prod.ext
  · apply line_injective
    change _ = I * lineCoord x ((morphism hψ).graphDu H₀ H₀ x v).1
    rw [graph_first,graph_first]
    rfl
  · apply line_injective
    change _ = I * lineCoord _ ((morphism hψ).graphDu H₀ H₀ x v).2
    rw [graph_second,graph_second,derivative_eval e,derivative_eval e,evaluation_J]

theorem coefficient (x : X) (i : Fin n) :
    D.coeff productJ Θ₀ Θ₀ H₀ H₀ x i =
      ⟨D.identify x ((morphism hψ).graphDu H₀ H₀ x (D.frame x i)),0,0,0⟩ := by
  have hz := ((morphism hψ).dbar_zero_iff productJ productJ).mpr (morphism_higgs hψ).1
  have hθ (z : X) (b : ℂ) : productTensor.theta z b = 0 := rfl
  simp only [GraphChart.coeff,hz,hθ,Prod.mk_zero_zero,map_zero,graph_J,smul_smul,I_mul_I,
    neg_one_smul,sub_neg_eq_add,add_neg_cancel,smul_zero,zero_sub,neg_zero,add_zero]
  rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem fiberForm_J (x : X) (v : TX x) :
    fiberForm x v (productJ.J x v) = ‖fiberCoord x v‖ ^ 2 := by
  rw [fiberForm_eq]
  change area (fiberCoord x v) (I * fiberCoord x v) = _
  simp [area,Complex.sq_norm,Complex.normSq_apply]

include hD in
theorem first_trace (x : X) : D.firstTrace fiberForm x = 1 := by
  have h := trace_eval hl D hD x 0
  simpa [GraphChart.firstTrace,fiberForm_J,evaluation] using h

include hD in
theorem second_trace {a b : ℂ} (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (x : X) :
    D.secondTrace fiberForm x = 1 + ‖a‖ ^ 2 / l := by
  simp only [GraphChart.secondTrace,(morphism_higgs hψ).1 x,fiberForm_J,derivative_eval e]
  exact trace_eval hl D hD x a

theorem basic_trace (x : X) : D.basicTrace 0 0 x = 0 := by
  simp [GraphChart.basicTrace,GraphChart.basicSum]

variable [∀ x, (D.tangent x).HasOrthogonalProjection]

include hD in
theorem correction {a b : ℂ} (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (x : X) (i : Fin n) :
    (D.coeff productJ Θ₀ Θ₀ H₀ H₀ x i).correction (D.tangent x) =
      -(2 * ‖evaluation x (a/2) (D.frame x i)‖ ^ 2) := by
  have hh (v : TX x) : (fiberCoord x v + evaluation x a v) / 2 = evaluation x (a/2) v := by
    change (fiberCoord x v + (fiberCoord x v + a * baseCoord x v)) / 2 =
      fiberCoord x v + a/2 * baseCoord x v
    ring
  rw [coefficient]
  simp only [Components.correction,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sub_zero,add_zero]
  rw [diagonal_projection hl D hD,graph_first,graph_second,derivative_eval e,
    hh,diagonal_norm hl D hD]

include hD in
theorem correction_trace {a b : ℂ} (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (x : X) :
    D.tangentialTrace productJ Θ₀ Θ₀ H₀ H₀ x = -(2 * (1 + ‖a/2‖ ^ 2 / l)) := by
  simp only [GraphChart.tangentialTrace,correction hl D hD e,Finset.sum_neg_distrib,
    ← Finset.mul_sum,trace_eval hl D hD]

local instance : CompactSpace Torus := compact

/-- The square of the source form in the translation frame. -/
theorem square_density (l : ℝ) :
    Subexamples.Conic.Elliptic.wedge (sourceForm l) (sourceForm l)
      (1,0) (I,0) (0,1) (0,I) = 2 * l := by
  simp [Subexamples.Conic.Elliptic.wedge,sourceForm,area]
  ring

def productVolume (l : ℝ) : Measure X := ENNReal.ofReal (2*l) • flatArea.prod flatArea

include hl in
theorem productVolume_mass : (productVolume l).real Set.univ = 2*l := by
  rw [productVolume,Measure.real,smul_apply,measure_univ,smul_eq_mul,mul_one]
  exact ENNReal.toReal_ofReal (by positivity)

include hD in
theorem pullback_eq (hdim : n = 2) :
    D.pullbackDegree productJ Θ₀ Θ₀ H₀ H₀ fiberForm fiberForm 0 0 (productVolume l) =
      graphDegree ψ l := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  simp only [GraphChart.pullbackDegree,first_trace hl D hD,second_trace hl D hD e,
    basic_trace D,correction_trace hl D hD e,hdim,integral_const,productVolume_mass hl,
    smul_eq_mul,Nat.cast_ofNat,degree_formula hψ,areaDegree_eq e,norm_div,norm_ofNat]
  have hn := hl.ne'
  field_simp
  ring

theorem fiberwise (hψ : MDifferentiable C C ψ) : (morphism hψ).FiberwiseHolomorphic :=
  (morphism hψ).fiberwise_of_pseudoholomorphic productJ productJ (morphism_higgs hψ).1

/-- Definition 6.9 for the two trivial factors and zero basic correction. -/
theorem metric_eq (hψ : MDifferentiable C C ψ) :
    (morphism hψ).metricDegree productJ Θ₀ Θ₀ H₀ H₀ (productMetric hl)
      (fiberwise hψ) fiberForm fiberForm 0 0 (productVolume l) = graphDegree ψ l := by
  exact pullback_eq hl _ ((morphism hψ).unitaryChart_isUnitaryFor (productMetric hl) (fiberwise hψ))
    (by simp [SmoothMorphism.sourceDim,Module.finrank_prod])

/-- Example 6.12 using the intrinsic morphism equations and degree. -/
theorem metric_example612 (hψ : MDifferentiable C C ψ) :
    let d := (morphism hψ).metricDegree productJ Θ₀ Θ₀ H₀ H₀ (productMetric hl)
      (fiberwise hψ) fiberForm fiberForm 0 0 (productVolume l)
    (morphism hψ).IsHiggs productJ productJ Θ₀ Θ₀ ∧
      d = areaDegree ψ / 2 ∧ 0 ≤ d ∧
      (d = 0 ↔ (morphism hψ).IsFlat H₀ H₀) ∧
      ((morphism hψ).IsFlat H₀ H₀ ↔ ∀ x y, ψ x = ψ y) := by
  dsimp only
  rw [metric_eq hl hψ]
  refine ⟨morphism_higgs hψ, degree_formula hψ l, ?_, degree_zero_iff hψ l,
    morphism_flat hψ⟩
  obtain ⟨a,b,e⟩ := affine_lift hψ
  rw [degree_formula hψ,areaDegree_eq e]
  positivity

end Shear
end NonlinearBKNMorphism.Examples.Square
