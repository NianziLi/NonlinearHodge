import ComplexFiberBundle.Geometry.GaugeTheory.HitchinParallelRadialFrame
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinRadialFamily

/-! # Differentiable transport of a flat connection family on a convex patch -/

noncomputable section

open CategoryTheory Set Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The flat connection family on a convex coordinate patch gives an
actual transport variation on its fundamental groupoid. The compact
region controls differentiation in the uniform norm. Both the transport
and its variation agree with the radial ODE on each arrow. -/
theorem exists_transportVariation_on_convex_patch {U K : Set E} [CompactSpace K]
    (convex : Convex ℝ U) (subset : U ⊆ K)
    (connection : ℝ → C(E,E →L[ℝ] A))
    (smooth : ∀ s, ContDiff ℝ 1 (connection s))
    (flat : ∀ s x, x ∈ U → ∀ v w, matrixCurvature (connection s) x v w = 0)
    (family : ℝ → C(K,E →L[ℝ] A)) (variation : C(K,E →L[ℝ] A))
    (familyDerivative : HasDerivAt family variation 0)
    (restrict : ∀ s (x : K), family s x = connection s x.val)
    (h : C(E,E →L[ℝ] A)) (hRestrict : ∀ x : K, variation x = h x.val) :
    ∃ D : TransportVariation (FundamentalGroupoid U) A,
      ∀ (x y : FundamentalGroupoid U) (f : x ⟶ y),
        (D.transport f : A) = radialTransport (connection 0) x.as.val (y.as.val - x.as.val) ∧
        D.variation f = radialTransportVariation (connection 0) h x.as.val (y.as.val - x.as.val) := by
  let FG := FundamentalGroupoid U
  let transport (x y : FG) (s : ℝ) :=
    (isUnit_radialTransport (connection s) x.as.val y.as.val).unit
  have value (x y : FG) (s : ℝ) :
      (transport x y s : A) = radialTransport (connection s) x.as.val (y.as.val - x.as.val) :=
    IsUnit.unit_spec _
  have derivative (x y : FG) : HasDerivAt (fun s => (transport x y s : A))
      (radialTransportVariation (connection 0) h x.as.val (y.as.val - x.as.val)) 0 := by
    let v := y.as.val - x.as.val
    have inside (t : Time) : x.as.val + t.val • v ∈ K := by
      apply subset
      simpa only [AffineMap.lineMap_apply_module', add_comm x.as.val] using
        convex.lineMap_mem x.as.property y.as.property t.property
    have d := hasDerivAt_radialTransport_of_local_family x.as.val v inside connection h
      family variation familyDerivative restrict hRestrict
    exact d.congr_of_eventuallyEq (Eventually.of_forall (value x y))
  let D : TransportVariation FG A := TransportVariation.ofFamily
    (fun {x y} _ => transport x y)
    (fun x s => by
      apply Units.ext
      rw [value, sub_self, radialTransport_zero]
      rfl)
    (fun {x y z} _ _ s => by
      apply Units.ext
      change (transport x z s : A) = (transport y z s : A) * (transport x y s : A)
      simp only [value]
      exact radialTransport_triangle_of_flat (connection s) (smooth s) convex (flat s)
        x.as.property y.as.property z.as.property)
    (fun {x y} _ => radialTransportVariation (connection 0) h x.as.val (y.as.val - x.as.val))
    (fun {x y} _ => derivative x y)
  exact ⟨D, fun x y _ => ⟨value x y 0,rfl⟩⟩

end NonlinearHodge.PaperGeometry.RelativeHolonomy
