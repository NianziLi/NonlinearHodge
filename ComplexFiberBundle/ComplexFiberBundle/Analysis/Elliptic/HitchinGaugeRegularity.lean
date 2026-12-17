import ComplexFiberBundle.Geometry.GaugeTheory.HitchinRadialTransport

/-! # Regularity of the infinitesimal gauge recovered from transport -/

noncomputable section

open Filter Set CategoryTheory
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- In the convention u' = -A(γ')u, the infinitesimal frame recovered
from monodromy is the negative of the usual covariant gauge parameter. -/
def gaugeDerivative (a h : E →L[ℝ] A) (z : A) : E →L[ℝ] A :=
  -h - ((ContinuousLinearMap.mul ℝ A).flip z).comp a +
    ((ContinuousLinearMap.mul ℝ A) z).comp a

omit [CompleteSpace A] in
@[simp] theorem gaugeDerivative_apply (a h : E →L[ℝ] A) (z : A) (v : E) :
    gaugeDerivative a h z v = -h v - a v * z + z * a v := rfl

/-- Gauge value at the endpoint of a straight path in terms of its
transport and transport variation. -/
def gaugeAlongRadial (a h : C(E,E →L[ℝ] A)) (x : E) (q : A) (v : E) : A :=
  (radialTransportVariation a h x v + radialTransport a x v * q) *
    Ring.inverse (radialTransport a x v)

theorem hasFDerivAt_gaugeAlongRadial (a h : C(E,E →L[ℝ] A)) (x : E) (q : A) :
    HasFDerivAt (gaugeAlongRadial a h x q) (gaugeDerivative (a x) (h x) q) 0 := by
  have d := hasFDerivAt_radialTransport a x
  have hInv : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℝ A)) (radialTransport a x 0) := by
    rw [radialTransport_zero]
    convert hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ) using 1
    ext v
    simp [ContinuousLinearMap.mulLeftRight]
  have dInv := hInv.comp (0 : E) d
  have dNum := (hasFDerivAt_radialTransportVariation a h x).add (d.mul_const' q)
  refine (dNum.mul' dInv).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [gaugeDerivative, Ring.inverse_one, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mulLeftRight, ContinuousLinearMap.smulRight_apply, smul_eq_mul, sub_eq_add_neg]
  abel

section Reconstruction

variable {X : Type*} [Groupoid X]
  (D : TransportVariation X A) (point : E → X) (z : X → A)
  (gaugeLaw : ∀ {p q : X} (f : p ⟶ q),
    D.variation f = z q * (D.transport f : A) - (D.transport f : A) * z p)
  (a h : C(E,E →L[ℝ] A))

include gaugeLaw in
/-- If the arrows in a chart are realized by the straight paths, the
pointwise gauge on the transport groupoid satisfies the differential
gauge equation in that chart. -/
theorem hasFDerivAt_gauge_of_radialPaths (x : E)
    (paths : ∀ᶠ v in 𝓝 (0 : E), ∃ P : point x ⟶ point (x + v),
      ↑(D.transport P) = radialTransport a x v ∧
      D.variation P = radialTransportVariation a h x v) :
    HasFDerivAt (fun y => z (point y)) (gaugeDerivative (a x) (h x) (z (point x))) x := by
  have localEq : (fun v => z (point (x + v))) =ᶠ[𝓝 (0 : E)] gaugeAlongRadial a h x (z (point x)) := by
    filter_upwards [paths] with v hv
    obtain ⟨P,hP,dP⟩ := hv
    have k : z (point (x + v)) * (D.transport P : A) =
        D.variation P + (D.transport P : A) * z (point x) :=
      (sub_eq_iff_eq_add.mp (gaugeLaw P).symm)
    have calcEq := congrArg (fun w : A => w * Ring.inverse (D.transport P : A)) k
    change (z (point (x + v)) * (D.transport P : A)) * Ring.inverse (D.transport P : A) =
      (D.variation P + (D.transport P : A) * z (point x)) * Ring.inverse (D.transport P : A) at calcEq
    rw [mul_assoc, Ring.mul_inverse_cancel _ (D.transport P).isUnit, mul_one, hP,dP] at calcEq
    exact calcEq
  have d := (hasFDerivAt_gaugeAlongRadial a h x (z (point x))).congr_of_eventuallyEq localEq
  have d0 : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x
  have d' : HasFDerivAt (fun v => z (point (x + v)))
      (gaugeDerivative (a x) (h x) (z (point x))) (x - x) := by
    rwa [sub_self]
  have dFinal := d'.comp (f := fun y : E => y - x) x d0
  have eq : (fun v => z (point (x + v))) ∘ (fun y => y - x) = fun y => z (point y) := by
    funext y
    dsimp only [Function.comp_apply]
    rw [add_comm x,sub_add_cancel]
  simpa only [eq,ContinuousLinearMap.comp_id] using dFinal

end Reconstruction


section Smooth

omit [CompleteSpace A] in
/-- The covariant gauge equation bootstraps a differentiable gauge
to smoothness wherever its connection coefficients and their
variation are smooth. -/
theorem contDiffOn_gauge_of_covariant_derivative (domain : Set E) (openDomain : IsOpen domain)
    (a h : E → E →L[ℝ] A) (z : E → A)
    (ha : ContDiffOn ℝ ∞ a domain) (hh : ContDiffOn ℝ ∞ h domain)
    (derivative : ∀ x ∈ domain, HasFDerivAt z (gaugeDerivative (a x) (h x) (z x)) x) :
    ContDiffOn ℝ ∞ z domain := by
  have differentiable : DifferentiableOn ℝ z domain :=
    fun x hx => (derivative x hx).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using differentiable.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin openDomain.uniqueDiffOn]
    refine ⟨differentiable,by simp,?_⟩
    have right : ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => (ContinuousLinearMap.mul ℝ A).flip (z x)) domain :=
      (ContinuousLinearMap.mul ℝ A).flip.contDiff.comp_contDiffOn ih
    have left : ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => (ContinuousLinearMap.mul ℝ A) (z x)) domain :=
      (ContinuousLinearMap.mul ℝ A).contDiff.comp_contDiffOn ih
    have order : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    have finite : ContDiffOn ℝ (n : WithTop ℕ∞) a domain := ha.of_le order
    have dh : ContDiffOn ℝ (n : WithTop ℕ∞) h domain := hh.of_le order
    refine ((dh.neg.sub (right.clm_comp finite)).add (left.clm_comp finite)).congr ?_
    intro x hx
    exact (derivative x hx).hasFDerivWithinAt.fderivWithin (openDomain.uniqueDiffOn x hx)

end Smooth


section FundamentalGroupoid

/-- The generator criterion reconstructs the unique normalized gauge
together with its smoothness and covariant derivative in a framed
coordinate domain. The sign of the gauge comes from the convention
for parallel transport of d+A. -/
theorem existsUnique_smooth_gauge_of_fundamentalGenerators
    {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (D : TransportVariation (FundamentalGroupoid M) A) (b : FundamentalGroupoid M) (q : A)
    (generators : Set (End b)) (generates : Subgroup.closure generators = ⊤)
    (loops : ∀ ℓ ∈ generators,
      D.variation ℓ.asHom = q * (D.transport ℓ.asHom : A) - (D.transport ℓ.asHom : A) * q)
    (point : E → FundamentalGroupoid M) (domain : Set E) (openDomain : IsOpen domain)
    (a h : C(E,E →L[ℝ] A)) (ha : ContDiffOn ℝ ∞ a domain) (hh : ContDiffOn ℝ ∞ h domain)
    (paths : ∀ x ∈ domain, ∀ᶠ v in 𝓝 (0 : E), ∃ P : point x ⟶ point (x + v),
      ↑(D.transport P) = radialTransport a x v ∧
      D.variation P = radialTransportVariation a h x v) :
    ∃! z : FundamentalGroupoid M → A, (z b = q ∧
        (∀ {p r : FundamentalGroupoid M} (P : p ⟶ r),
          D.variation P = z r * (D.transport P : A) - (D.transport P : A) * z p)) ∧
      ContDiffOn ℝ ∞ (fun x => -(z (point x))) domain ∧
      ∀ x ∈ domain, ∀ v : E,
        h x v = fderiv ℝ (fun y => -(z (point y))) x v +
          a x v * (-(z (point x))) - (-(z (point x))) * a x v := by
  obtain ⟨z,hz,unique⟩ := (D.existsUnique_gauge_iff_fundamentalGenerators b q generators generates).mp loops
  have derivative (x : E) (hx : x ∈ domain) :
      HasFDerivAt (fun y => z (point y)) (gaugeDerivative (a x) (h x) (z (point x))) x :=
    hasFDerivAt_gauge_of_radialPaths D point z hz.2 a h x (paths x hx)
  refine ⟨z,⟨hz,(contDiffOn_gauge_of_covariant_derivative domain openDomain a h
      (fun x => z (point x)) ha hh derivative).neg,?_⟩,fun w hw => unique w hw.1⟩
  intro x hx v
  rw [(derivative x hx).fun_neg.fderiv]
  simp [gaugeDerivative_apply, sub_eq_add_neg]
  abel

end FundamentalGroupoid

end NonlinearHodge.PaperGeometry.RelativeHolonomy
