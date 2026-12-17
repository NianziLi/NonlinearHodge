import ComplexFiberBundle.Geometry.GaugeTheory.HitchinRadialTransport

/-! # Radial transport of a differentiable connection family -/

noncomputable section

open Filter Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The straight path as a continuous map into a compact coordinate
region containing the segment. -/
def radialPath {K : Set E} (x v : E) (inside : ∀ t : Time, x + t.val • v ∈ K) : C(Time,K) :=
  ⟨fun t => ⟨x + t.val • v, inside t⟩,
    (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _⟩

/-- A differentiable family of one-forms on a compact coordinate
region differentiates every fixed radial transport it contains. -/
theorem hasDerivAt_radialTransport_of_local_family {K : Set E} [CompactSpace K]
    (x v : E) (inside : ∀ t : Time, x + t.val • v ∈ K)
    (connection : ℝ → C(E,E →L[ℝ] A)) (h : C(E,E →L[ℝ] A))
    (family : ℝ → C(K,E →L[ℝ] A)) (variation : C(K,E →L[ℝ] A))
    (dFamily : HasDerivAt family variation 0)
    (restrict : ∀ s (y : K), family s y = connection s y.val)
    (hRestrict : ∀ y : K, variation y = h y.val) :
    HasDerivAt (fun s => radialTransport (connection s) x v)
      (radialTransportVariation (connection 0) h x v) 0 := by
  let path := radialPath x v inside
  let velocity := ContinuousMap.const Time v
  let coefficients := fun s => pathCoefficient path velocity (family s)
  have same (s : ℝ) : coefficients s = radialCoefficient (connection s) x v := by
    ext t
    rw [pathCoefficient_apply, restrict]
    rfl
  have variation_eq : pathCoefficient path velocity variation = radialCoefficient h x v := by
    ext t
    rw [pathCoefficient_apply,hRestrict]
    rfl
  have dCoeff := hasDerivAt_pathCoefficient path velocity dFamily
  change HasDerivAt coefficients (pathCoefficient path velocity variation) 0 at dCoeff
  rw [funext same, variation_eq] at dCoeff
  exact (hasFDerivAt_transport (radialCoefficient (connection 0) x v)).comp_hasDerivAt 0 dCoeff

/-- Transport along the fixed radial path of a differentiable connection
family has the radial variation used in reconstruction. The local
one-forms can be extended off the compact coordinate region. -/
theorem radialTransport_pair_of_local_family {K : Set E} [CompactSpace K]
    (x v : E) (inside : ∀ t : Time, x + t.val • v ∈ K)
    (a h : C(E,E →L[ℝ] A)) (family : ℝ → C(K,E →L[ℝ] A))
    (variation : C(K,E →L[ℝ] A)) (dFamily : HasDerivAt family variation 0)
    (connection_eq : ∀ k : K, family 0 k = a k.val)
    (variation_eq : ∀ k : K, variation k = h k.val)
    (transport : ℝ → A) (δ : A) (dTransport : HasDerivAt transport δ 0)
    (transport_eq : transport =ᶠ[𝓝 0] fun s =>
      solution (pathCoefficient (radialPath x v inside) (ContinuousMap.const Time v) (family s)) endTime) :
    transport 0 = radialTransport a x v ∧ δ = radialTransportVariation a h x v := by
  let γ := radialPath x v inside
  let w := ContinuousMap.const Time v
  let coefficients := fun s => pathCoefficient γ w (family s)
  have base : coefficients 0 = radialCoefficient a x v := by
    ext i
    rw [pathCoefficient_apply,connection_eq]
    rfl
  have varied : pathCoefficient γ w variation = radialCoefficient h x v := by
    ext i
    rw [pathCoefficient_apply,variation_eq]
    rfl
  have dCoefficients : HasDerivAt coefficients (radialCoefficient h x v) 0 := by
    rw [← varied]
    exact hasDerivAt_pathCoefficient γ w dFamily
  have d := (hasFDerivAt_transport (coefficients 0)).comp_hasDerivAt (0 : ℝ) dCoefficients
  have d' := d.congr_of_eventuallyEq transport_eq
  refine ⟨?_, dTransport.unique ?_⟩
  · have e := transport_eq.self_of_nhds
    change transport 0 = solution (coefficients 0) endTime at e
    rwa [base] at e
  · change HasDerivAt transport (solutionVariation (coefficients 0) (radialCoefficient h x v) endTime) 0 at d'
    rwa [base] at d'

end NonlinearHodge.PaperGeometry.RelativeHolonomy
