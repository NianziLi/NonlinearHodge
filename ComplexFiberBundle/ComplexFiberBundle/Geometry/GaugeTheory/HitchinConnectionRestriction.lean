import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Restricting a framed connection to a path -/

noncomputable section

open Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {K E A : Type*}
  [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- In a fixed frame the coefficient for parallel transport of d+A is
the negative of A evaluated along the velocity of the path. This
restriction is bounded in the uniform norms. -/
def pathCoefficient (γ : C(Time,K)) (velocity : C(Time,E)) :
    C(K,E →L[ℝ] A) →L[ℝ] C(Time,A) := by
  let L : C(K,E →L[ℝ] A) →ₗ[ℝ] C(Time,A) :=
    { toFun := fun f => ⟨fun t => -f (γ t) (velocity t),
        ((f.continuous.comp γ.continuous).clm_apply velocity.continuous).neg⟩
      map_add' := by
        intro f g
        ext t
        change -(f (γ t) (velocity t) + g (γ t) (velocity t)) = _
        rw [neg_add]
        rfl
      map_smul' := by
        intro c f
        ext t
        change -(c • f (γ t) (velocity t)) = c • -f (γ t) (velocity t)
        rw [smul_neg] }
  have bound (f : C(K,E →L[ℝ] A)) : ‖L f‖ ≤ ‖velocity‖ * ‖f‖ := by
    apply (ContinuousMap.norm_le (L f) (mul_nonneg (norm_nonneg velocity) (norm_nonneg f))).2
    intro t
    change ‖-f (γ t) (velocity t)‖ ≤ _
    rw [norm_neg, mul_comm ‖velocity‖]
    exact ((f (γ t)).le_opNorm (velocity t)).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm velocity _)
        (norm_nonneg _) (norm_nonneg _))
  exact LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := C(K,E →L[ℝ] A))
    (F := C(Time,A)) L ‖velocity‖ bound

@[simp] theorem pathCoefficient_apply (γ : C(Time,K)) (velocity : C(Time,E))
    (f : C(K,E →L[ℝ] A)) (t : Time) :
    pathCoefficient γ velocity f t = -f (γ t) (velocity t) := rfl

private theorem map_hasDerivAt {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {f : ℝ → V} {v : V} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => L (f t)) (L v) 0 :=
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h


section Gauge

variable {E A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {K : Set E} [CompactSpace K]

omit [CompleteSpace A] in
/-- Differentiation commutes with restriction to a fixed framed path. -/
theorem hasDerivAt_pathCoefficient (γ : C(Time,K)) (velocity : C(Time,E))
    {family : ℝ → C(K,E →L[ℝ] A)} {variation : C(K,E →L[ℝ] A)}
    (h : HasDerivAt family variation 0) :
    HasDerivAt (fun s => pathCoefficient γ velocity (family s))
      (pathCoefficient γ velocity variation) 0 :=
  map_hasDerivAt (V := C(K,E →L[ℝ] A)) (W := C(Time,A)) (pathCoefficient γ velocity) h

omit [CompleteSpace A] in
/-- Restrict the covariant infinitesimal gauge equation
δA = dζ + [A,ζ] to a path in a fixed frame. The frame for the
transport convention u' = -A(γ')u has infinitesimal generator -ζ. -/
theorem pathCoefficient_gauge_of_covariant
    (γ : C(Time,K)) (velocity : C(Time,E))
    (connection variation derivative : C(K,E →L[ℝ] A))
    (sectionValue : E → A) (sectionRestrict : C(K,A))
    (restrict_eq : ∀ x : K, sectionRestrict x = sectionValue x.val)
    (section_derivative : ∀ x : K, HasFDerivAt sectionValue (derivative x) x.val)
    (speed : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => (γ (Set.projIcc 0 1 zero_le_one r)).val)
        (velocity (Set.projIcc 0 1 zero_le_one t)) t)
    (covariant : ∀ (x : K) (w : E), variation x w = derivative x w +
      connection x w * sectionRestrict x - sectionRestrict x * connection x w) :
    let z : C(Time,A) := -(sectionRestrict.comp γ)
    let a := pathCoefficient γ velocity connection
    let h := pathCoefficient γ velocity variation
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend z)
      (extend h t + extend a t * extend z t - extend z t * extend a t) t := by
  dsimp only
  intro t ht
  let r := Set.projIcc 0 1 zero_le_one t
  let x := γ r
  have derivative' := (section_derivative x).comp_hasDerivAt t (speed t ht)
  have d : HasDerivAt (extend (-(sectionRestrict.comp γ))) (-(derivative x (velocity r))) t := by
    apply derivative'.neg.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    change -(sectionRestrict (γ (Set.projIcc 0 1 zero_le_one y))) =
      -sectionValue (γ (Set.projIcc 0 1 zero_le_one y)).val
    rw [restrict_eq]
  refine d.congr_deriv ?_
  simp only [extend, Function.comp_apply, pathCoefficient_apply, ContinuousMap.neg_apply, ContinuousMap.comp_apply]
  change -(derivative x (velocity r)) =
    -(variation x (velocity r)) + -(connection x (velocity r)) * -(sectionRestrict x) -
      -(sectionRestrict x) * -(connection x (velocity r))
  rw [covariant]
  noncomm_ring


omit [CompleteSpace A] in
/-- A covariant gauge variation restricts to an infinitesimal gauge
loop in the path-transport calculation. All loops in the same frame
at the same base point have the same infinitesimal conjugator. -/
theorem infinitesimalGaugeLoop_of_covariant
    (γ : C(Time,K)) (velocity : C(Time,E)) (closed : γ endTime = γ zeroTime)
    (family : ℝ → C(K,E →L[ℝ] A)) (variation derivative : C(K,E →L[ℝ] A))
    (family_derivative : HasDerivAt family variation 0)
    (sectionValue : E → A) (sectionRestrict : C(K,A))
    (restrict_eq : ∀ x : K, sectionRestrict x = sectionValue x.val)
    (section_derivative : ∀ x : K, HasFDerivAt sectionValue (derivative x) x.val)
    (speed : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => (γ (Set.projIcc 0 1 zero_le_one r)).val)
        (velocity (Set.projIcc 0 1 zero_le_one t)) t)
    (covariant : ∀ (x : K) (w : E), variation x w = derivative x w +
      family 0 x w * sectionRestrict x - sectionRestrict x * family 0 x w) :
    InfinitesimalGaugePath (-(sectionRestrict (γ zeroTime))) (-(sectionRestrict (γ zeroTime)))
      [fun ε => pathCoefficient γ velocity (family ε)] := by
  let z := -(sectionRestrict.comp γ)
  have graph := pathCoefficient_gauge_of_covariant γ velocity (family 0) variation derivative
    sectionValue sectionRestrict restrict_eq section_derivative speed covariant
  let L : C(K,E →L[ℝ] A) →L[ℝ] C(Time,A) := pathCoefficient γ velocity
  have variation' := map_hasDerivAt (V := C(K,E →L[ℝ] A)) (W := C(Time,A)) L family_derivative
  have last : z endTime = z zeroTime := by
    change -sectionRestrict (γ endTime) = -sectionRestrict (γ zeroTime)
    rw [closed]
  have tail : InfinitesimalGaugePath (z endTime) (z zeroTime) [] := by
    rw [last]
    exact .nil _
  exact InfinitesimalGaugePath.cons (fun ε : ℝ => L (family ε)) (L variation) z variation' graph tail

end Gauge

end NonlinearHodge.PaperGeometry.RelativeHolonomy
