import NonlinearBKNMorphism.Geometry.HodgeVariation.MovingCoordinateSecants
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.MovingCechOperator

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open scoped NNReal



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Z : Type*} [TopologicalSpace Z] {z : Z}

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : Z → E}

/-- Data at one moving triple intersection. The discrepancy between
the two routes into the second chart is u-v. Comparing the two
routes after passage to the third chart yields the second identity.
The evaluations may depend on the parameter and on the unknowns. -/
structure Triple (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (F : Z → E) (z : Z) where
  ij : Z → E →L[ℂ] ℂ
  jk : Z → E →L[ℂ] ℂ
  ik : Z → E →L[ℂ] ℂ
  cij : ContinuousAt ij z
  cjk : ContinuousAt jk z
  cik : ContinuousAt ik z
  b : Z → B
  u : Z → ℂ
  v : Z → ℂ
  cb : ContinuousAt b z
  cu : ContinuousAt u z
  cv : ContinuousAt v z
  G : B × ℂ → ℂ
  L : B × ℂ →L[ℂ] ℂ
  hd : HasStrictFDerivAt G L (b z,u z)
  first : ∀ᶠ t in 𝓝 z, ij t (F t) = u t - v t
  second : ∀ᶠ t in 𝓝 z, ik t (F t) - jk t (F t) =
    G (b t,u t) - G (b t,v t)

namespace Triple
variable (P : Triple B F z)

/-- Ordinary tangent-chart cocycle relation at the center. -/
def Closed (v : E) : Prop :=
  P.ik z v - P.jk z v = P.L (0,1) * P.ij z v

theorem compatibility (h : F z = 0) :
    ∃ Q : Z → E →L[ℂ] ℂ, ContinuousAt Q z ∧
      (∀ᶠ t in 𝓝 z, Q t (F t) = 0) ∧
      ∀ v, Q z v = 0 ↔ P.Closed v := by
  have h₁ := P.first.self_of_nhds
  rw [h,map_zero] at h₁
  obtain ⟨c,hc,hc',hc''⟩ := secant P.cb P.cu P.cv (sub_eq_zero.mp h₁.symm) P.hd
  let Q := fun t => P.ik t - P.jk t - c t • P.ij t
  refine ⟨Q,(P.cik.sub P.cjk).sub (hc.smul P.cij),?_,?_⟩
  · filter_upwards [P.first,P.second] with t ht ht'
    change P.ik t (F t) - P.jk t (F t) - c t * P.ij t (F t) = 0
    rw [ht',ht,hc'',sub_self]
  · intro v
    change P.ik z v - P.jk z v - c z * P.ij z v = 0 ↔ _
    rw [hc',sub_eq_zero]
    rfl
end Triple

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
