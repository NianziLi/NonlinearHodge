import NonlinearBKNMorphism.Geometry.Correspondence.MatrixPluriharmonic
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuTraceSign
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixReductionForm

/-!
# From Siu vanishing of the Gram form to the principal equations

The Gram form is the image of twice the compact connection coefficient.
The two Maurer–Cartan identities imply compatibility of the brackets
on the image of that coefficient. This suffices for the commutation of
the holomorphic components. Evaluating the mixed identity on a complex
line gives the real trace equation.
-/

noncomputable section
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open ComplexFiberBundle.Geometry.HarmonicMetrics
open Filter

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

namespace MatrixMetric
open ReductiveGroup Hamiltonian PrincipalEquations

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ}

local instance gramTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance gramModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance gramCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule

local notation "𝕚" => Complex.I

section Comparison

variable {B E : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {C : E → E → E} {δ : B → B → E} {s : B}
    {H R : B → HMat n} {Γ : E →L[ℂ] HMat n}

private theorem gram_derivative
    (hd : ∀ v, DifferentiableAt ℝ (fun t => δ t v) s)
    (hH : ContDiffAt ℝ ∞ H s) (hR : ContDiffAt ℝ ∞ R s)
    (he : ∀ᶠ t in 𝓝 s, ∀ v, reductionForm H R t v = Γ (δ t v)) (a b : B) :
    fderiv ℝ (reductionForm H R) s a b = Γ (fderiv ℝ (fun t => δ t b) s a) := by
  have eq : (fun t => reductionForm H R t b) =ᶠ[𝓝 s] (Γ.restrictScalars ℝ) ∘
      (fun t => δ t b) := he.mono fun _ h => h b
  have d := (Γ.restrictScalars ℝ).hasFDerivAt.comp s (hd b).hasFDerivAt
  have h := DFunLike.congr_fun ((d.congr_of_eventuallyEq eq).fderiv) a
  rw [fderiv_clm_apply (reductionForm_differentiableAt hH hR) (differentiableAt_const b)] at h
  simpa using h

private theorem gram_bracket
    (hd : ∀ v, DifferentiableAt ℝ (fun t => δ t v) s)
    (mc : ∀ a b, fderiv ℝ (fun t => δ t b) s a - fderiv ℝ (fun t => δ t a) s b +
      C (δ s a) (δ s b) = 0)
    (hH : ContDiffAt ℝ ∞ H s) (hR : ContDiffAt ℝ ∞ R s)
    (hHR : ∀ᶠ t in 𝓝 s, H t * R t = 1)
    (he : ∀ᶠ t in 𝓝 s, ∀ v, reductionForm H R t v = Γ (δ t v)) (a b : B) :
    Γ (C (δ s a) (δ s b)) =
      Siu.br (reductionForm H R s a) (reductionForm H R s b) := by
  have h := congrArg Γ (mc a b)
  rw [map_add,map_zero,map_sub,← gram_derivative hd hH hR he,
      ← gram_derivative hd hH hR he,reductionForm_mc hH hR hHR a b] at h
  exact (neg_add_eq_zero.mp h).symm

private theorem complex_pair (hC : IsBilinearMap ℂ C) (x y z w : E)
    (hr : C x z - C y w = 0) (hi : C x w + C y z = 0) :
    C (x - 𝕚 • y) (z - 𝕚 • w) = 0 := by
  let c := hC.toLinearMap
  change c (x - 𝕚 • y) (z - 𝕚 • w) = 0
  have hr' : c x z = c y w := sub_eq_zero.mp hr
  have hi' : c x w = -c y z := eq_neg_of_add_eq_zero_left hi
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hr',hi',
    smul_sub,smul_neg,smul_smul 𝕚 𝕚,Complex.I_mul_I,neg_one_smul]
  abel

private theorem gram_equations
    (hC : IsBilinearMap ℂ C)
    (hd : ∀ v, DifferentiableAt ℝ (fun t => δ t v) s)
    (mc : ∀ a b, fderiv ℝ (fun t => δ t b) s a - fderiv ℝ (fun t => δ t a) s b +
      C (δ s a) (δ s b) = 0)
    (α : B → B →ₗ[ℝ] E) (hα : ∀ t a, α t a = (2 : ℝ)⁻¹ • δ t a)
    (hΓ : Function.Injective Γ)
    (hH : ContDiffAt ℝ ∞ H s) (hR : ContDiffAt ℝ ∞ R s)
    (hHR : ∀ᶠ t in 𝓝 s, H t * R t = 1)
    (hv : ∀ a b, Siu.Vanishing ((𝕚 • ContinuousLinearMap.id ℂ B).restrictScalars ℝ)
      (reductionForm H R) s a b)
    (he : ∀ᶠ t in 𝓝 s, ∀ v, reductionForm H R t v = Γ (δ t v)) :
    (∀ a b, C (higgs α a s) (higgs α b s) = 0) ∧
    (∀ a, fderiv ℝ (fun t => α t a) s a +
      fderiv ℝ (fun t => α t (𝕚 • a)) s (𝕚 • a) = 0) := by
  let J := (𝕚 • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
  have hJ (a : B) : J (J a) = -a := by
    change 𝕚 • 𝕚 • a = -a
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  constructor
  · have hbr := gram_bracket hd mc hH hR hHR he
    have half (v : E) : (2 : ℝ)⁻¹ • v = (2 : ℂ)⁻¹ • v := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp
    have hθ (a : B) : higgs α a s =
        (-(2 : ℂ)⁻¹) • ((2 : ℂ)⁻¹ • (δ s a - 𝕚 • δ s (J a))) := by
      change -((2 : ℝ)⁻¹ • (α s a - 𝕚 • α s (J a))) = _
      rw [hα,hα,half,half,half,neg_smul,smul_comm 𝕚 (2 : ℂ)⁻¹,← smul_sub]
    intro a b
    have hc : C (δ s a - 𝕚 • δ s (J a)) (δ s b - 𝕚 • δ s (J b)) = 0 := by
      apply complex_pair hC
      · apply hΓ
        rw [map_zero,map_sub,hbr,hbr]
        exact (hv a b).2.1
      · apply hΓ
        rw [map_zero,map_add,hbr,hbr]
        exact (hv a b).2.2
    rw [hθ,hθ,hC.smul_left,hC.smul_left,hC.smul_right,hC.smul_right,hc]
    simp
  · have ha (a : B) : fderiv ℝ (fun t => α t a) s a =
        (2 : ℝ)⁻¹ • fderiv ℝ (fun t => δ t a) s a := by
      simp only [hα]
      exact DFunLike.congr_fun ((hd a).hasFDerivAt.const_smul (2 : ℝ)⁻¹).fderiv a
    intro a
    change fderiv ℝ (fun t => α t a) s a + fderiv ℝ (fun t => α t (J a)) s (J a) = 0
    rw [ha,ha,← smul_add]
    apply smul_eq_zero_of_right
    apply hΓ
    rw [map_zero,map_add,← gram_derivative hd hH hR he,← gram_derivative hd hH hR he]
    have ht : Siu.T J (reductionForm H R) s a (J a) = 0 := (hv a (J a)).1
    simp only [Siu.T,Siu.U,hJ,map_neg,Siu.br,mul_neg,neg_mul,sub_self,smul_zero,add_zero] at ht
    rw [← sub_eq_zero.mp ht]
    abel

end Comparison

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)

attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)

/-- A faithful differential identifying the Gram form with the dual
connection form transports the two Siu equations to a local lift. -/
theorem equations_of_gram {g : B → G} {s : B}
    (Γ : E →L[ℂ] HMat n) (hΓ : Function.Injective Γ)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g s)
    {H R : B → HMat n} (hH : ContDiffAt ℝ ∞ H s) (hR : ContDiffAt ℝ ∞ R s)
    (hHR : ∀ᶠ t in 𝓝 s, H t * R t = 1)
    (hv : ∀ a b, Siu.Vanishing ((𝕚 • ContinuousLinearMap.id ℂ B).restrictScalars ℝ)
      (reductionForm H R) s a b)
    (he : ∀ᶠ t in 𝓝 s, ∀ v, reductionForm H R t v =
      Γ (dualForm m.conjugation.realLinear g t v)) :
    m.Equations g s := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  have hC : IsBilinearMap ℂ (commutator G (L := E)) := commutator_bilinear
  have hσ : ∀ a b, m.conjugation.realLinear (commutator G a b) =
      commutator G (m.conjugation.realLinear a) (m.conjugation.realLinear b) :=
    m.conjugation.bracket hC (map_range_closed m.group.subtype m.inclusion)
  refine gram_equations hC ?_ (dualForm_flat m.conjugation.realLinear hσ hg)
    (m.coefficient g) (m.coefficient_apply g) hΓ hH hR hHR hv he
  intro v
  have hs : ContDiffAt ℝ ∞ (fun t => adjoint E (g t)) s := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro b
    exact (contMDiffAt_iff_contDiffAt.mp
      (((smooth_adjoint_apply (K := G) b) (g s)).comp s hg)).contDiffWithinAt
  let T := (m.conjugation.realLinear - LinearMap.id : E →ₗ[ℝ] E).toContinuousLinearMap
  exact (hs.differentiableAt (by simp)).clm_apply
    (T.differentiableAt.comp s ((gaugeForm_smooth hg v).differentiableAt (by simp)))

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
