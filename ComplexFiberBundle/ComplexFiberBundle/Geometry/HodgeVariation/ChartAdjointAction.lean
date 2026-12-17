import Mathlib.Algebra.Lie.Semisimple.Basic
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import ComplexFiberBundle.Geometry.Energy.HiggsTangentQuadraticDifferential

noncomputable section
open Set Filter LieAlgebra
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

def conjugateChart (H : Charts G Z η) (e : η) (g : G) (w : Z) : Z :=
  H.c e (g * (H.c e).symm w * g⁻¹)

namespace ComplexSemisimple
variable (h : ComplexSemisimple H e)
include h

omit [IsTopologicalGroup G] in
theorem conjugate_center (g : G) :
    conjugateChart H e g (H.c e 1) = H.c e 1 := by
  simp [conjugateChart,(H.c e).left_inv h.identityChart]

theorem conjugate_derivative (g : G) :
    HasFDerivAt (conjugateChart H e g) (adjointAt H e g) (H.c e 1) := by
  obtain ⟨i,hi⟩ := H.cover g
  obtain ⟨k,hk⟩ := H.cover g⁻¹
  let a := H.c e 1
  have ha : a ∈ (H.c e).target := (H.c e).map_source h.identityChart
  have hs : (H.c e).symm a = 1 := (H.c e).left_inv h.identityChart
  let m (w : Z) := H.c i (g * (H.c e).symm w)
  have hm : DifferentiableAt ℂ m a := by
    have hd := h.mult i e i (H.c i g) a ((H.c i).map_source hi) ha (by
      rw [(H.c i).left_inv hi,hs,mul_one]
      exact hi)
    have hc : DifferentiableAt ℂ (fun w : Z => (H.c i g,w)) a :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have hh := hd.comp a hc
    simp only [Function.comp_def,(H.c i).left_inv hi] at hh
    exact hh
  have hg : m a = H.c i g := by simp [m,hs]
  have hh := h.mult i k e (m a) (H.c k g⁻¹)
    (hg.symm ▸ (H.c i).map_source hi) ((H.c k).map_source hk) (by
      rw [hg,(H.c i).left_inv hi,(H.c k).left_inv hk,mul_inv_cancel]
      exact h.identityChart)
  have hm' : DifferentiableAt ℂ (fun w : Z => (m w,H.c k g⁻¹)) a :=
    hm.prodMk (differentiableAt_const _)
  have hd := hh.comp a hm'
  have near : ∀ᶠ w in 𝓝 a, g * (H.c e).symm w ∈ (H.c i).source :=
    (continuousAt_const.mul ((H.c e).symm.continuousAt ha)).eventually
      ((H.c i).open_source.mem_nhds (by change g * (H.c e).symm a ∈ _; rw [hs,mul_one]; exact hi))
  have hf : DifferentiableAt ℂ (conjugateChart H e g) a := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [near] with w hw
    simp only [Function.comp_apply,m,(H.c i).left_inv hw,(H.c k).left_inv hk,conjugateChart]
  exact hf.hasFDerivAt

theorem conjugate_near (g : G) :
    ∀ᶠ z in 𝓝 (H.c e 1), (H.c e).symm (conjugateChart H e g z) =
      g * (H.c e).symm z * g⁻¹ := by
  have hc : ContinuousAt (fun z => g * (H.c e).symm z * g⁻¹) (H.c e 1) :=
    (continuousAt_const.mul ((H.c e).symm.continuousAt
      ((H.c e).map_source h.identityChart))).mul continuousAt_const
  have hm : g * (H.c e).symm (H.c e 1) * g⁻¹ ∈ (H.c e).source := by
    rw [(H.c e).left_inv h.identityChart,mul_one,mul_inv_cancel]
    exact h.identityChart
  filter_upwards [hc.eventually ((H.c e).open_source.mem_nhds hm)] with z hz
  exact (H.c e).left_inv hz

omit [IsTopologicalGroup G] in
theorem adjoint_unit : adjointAt H e 1 = ContinuousLinearMap.id ℂ Z := by
  have hm : conjugateChart H e 1 =ᶠ[𝓝 (H.c e 1)] id := by
    filter_upwards [(H.c e).open_target.mem_nhds
      ((H.c e).map_source h.identityChart)] with z hz
    simp [conjugateChart,(H.c e).right_inv hz]
  change fderiv ℂ (conjugateChart H e 1) (H.c e 1) = _
  rw [hm.fderiv_eq,fderiv_id]

theorem adjoint_product (g k : G) : adjointAt H e (g*k) =
    (adjointAt H e g).comp (adjointAt H e k) := by
  have hd := h.conjugate_derivative g
  have hd' : HasFDerivAt (conjugateChart H e g) (adjointAt H e g)
      (conjugateChart H e k (H.c e 1)) := by
    rw [h.conjugate_center]
    exact hd
  apply HasFDerivAt.unique (h.conjugate_derivative (g*k))
  apply (hd'.comp _ (h.conjugate_derivative k)).congr_of_eventuallyEq
  filter_upwards [h.conjugate_near k] with z hz
  change H.c e (g*k * (H.c e).symm z * (g*k)⁻¹) =
    H.c e (g * (H.c e).symm (conjugateChart H e k z) * g⁻¹)
  rw [hz,mul_inv_rev]
  simp only [mul_assoc]

theorem adjoint_inverse (g : G) (v : Z) :
    adjointAt H e g⁻¹ (adjointAt H e g v) = v := by
  rw [← ContinuousLinearMap.comp_apply,← h.adjoint_product,inv_mul_cancel,h.adjoint_unit]
  rfl

def adjointEquiv (g : G) : Z ≃ₗ[ℂ] Z where
  toLinearMap := (adjointAt H e g).toLinearMap
  invFun := adjointAt H e g⁻¹
  left_inv := h.adjoint_inverse g
  right_inv := by
    intro v
    change adjointAt H e g (adjointAt H e g⁻¹ v) = v
    simpa only [inv_inv] using h.adjoint_inverse g⁻¹ v

abbrev chartRing (h : ComplexSemisimple H e) : LieRing Z := by
  letI : Bracket Z Z := ⟨tangentBracket H e⟩
  exact LieRing.mk
    (by obtain ⟨a,_⟩ := h.semisimple; exact a)
    (by obtain ⟨_,b,_⟩ := h.semisimple; exact b)
    (by obtain ⟨_,_,c,_⟩ := h.semisimple; exact c)
    (by obtain ⟨_,_,_,d,_⟩ := h.semisimple; exact d)

abbrev chartAlgebra (h : ComplexSemisimple H e) :
    letI := h.chartRing
    LieAlgebra ℂ Z := by
  letI := h.chartRing
  exact LieAlgebra.mk (by obtain ⟨_,_,_,_,l,_⟩ := h.semisimple; exact l)

omit [IsTopologicalGroup G] in
theorem semisimple_chart :
    letI := h.chartRing
    letI := h.chartAlgebra
    LieAlgebra.IsSemisimple ℂ Z := by
  obtain ⟨_,_,_,_,_,hs⟩ := h.semisimple
  exact hs

def actionCurve (H : Charts G Z η) (e : η) (v z : Z) :=
  adjointAt H e ((H.c e).symm z) v

omit [IsTopologicalGroup G] in
theorem actionCurve_diff (v : Z) :
    DifferentiableAt ℂ (actionCurve H e v) (H.c e 1) := by
  by_contra hnd
  let _ := h.chartRing
  let _ := h.chartAlgebra
  let _ : LieAlgebra.IsSemisimple ℂ Z := h.semisimple_chart
  have hv : v = 0 := by
    apply (LieModule.isFaithful_iff' ℂ Z Z).mp inferInstance
    intro u
    rw [← lie_skew]
    change -fderiv ℂ (actionCurve H e v) (H.c e 1) u = 0
    rw [fderiv_zero_of_not_differentiableAt hnd]
    simp
  apply hnd
  rw [hv]
  unfold actionCurve
  simp only [map_zero]
  exact differentiableAt_const _

def chartKilling (h : ComplexSemisimple H e) : Z →ₗ[ℂ] Z →ₗ[ℂ] ℂ :=
  letI := h.chartRing
  letI := h.chartAlgebra
  killingForm ℂ Z

theorem actionCurve_conjugate (g : G) (v : Z) :
    actionCurve H e (adjointAt H e g v) =ᶠ[𝓝 (H.c e 1)]
      (adjointAt H e g) ∘ (actionCurve H e v ∘ conjugateChart H e g⁻¹) := by
  filter_upwards [h.conjugate_near g⁻¹] with y hy
  simp only [Function.comp_apply,actionCurve,hy,inv_inv]
  rw [← ContinuousLinearMap.comp_apply,← h.adjoint_product,
      ← ContinuousLinearMap.comp_apply,← h.adjoint_product]
  simp [mul_assoc]

theorem adjoint_bracket (g : G) (u v : Z) :
    adjointAt H e g (tangentBracket H e u v) =
      tangentBracket H e (adjointAt H e g u) (adjointAt H e g v) := by
  have hd : HasFDerivAt (actionCurve H e v) (fderiv ℂ (actionCurve H e v) (H.c e 1))
      (conjugateChart H e g⁻¹ (H.c e 1)) := by
    rw [h.conjugate_center]
    exact (h.actionCurve_diff v).hasFDerivAt
  have hs := hd.comp _ (h.conjugate_derivative g⁻¹)
  have hh := ((adjointAt H e g).hasFDerivAt.comp _ hs).congr_of_eventuallyEq
    (h.actionCurve_conjugate g v)
  change adjointAt H e g (fderiv ℂ (actionCurve H e v) (H.c e 1) u) =
    fderiv ℂ (actionCurve H e (adjointAt H e g v)) (H.c e 1) (adjointAt H e g u)
  rw [hh.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.adjoint_inverse]

theorem adjoint_killing (g : G) (u v : Z) :
    h.chartKilling (adjointAt H e g u) (adjointAt H e g v) = h.chartKilling u v := by
  let _ := h.chartRing
  let _ := h.chartAlgebra
  exact killing_transport (h.adjointEquiv g) (h.adjoint_bracket g) u v

end ComplexSemisimple
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
