import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasTransitionDerivative
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian

/-! # Holomorphic transition matrices of the total tangent atlas -/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault
universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

/-- Matrix taking tangent components in chart i to components in chart j. -/
def totalChange (i j : ι) (x : X) : (B × V) →L[ℂ] (B × V) :=
  fderiv ℂ ((k.chart j) ∘ (k.chart i).symm) (k.chart i x)

/-- The transition matrix is the product of the outgoing chart's Jacobian
and the inverse of the incoming chart's Jacobian. -/
theorem totalChange_eq (hinv : k.InverseHolomorphic) (i j : ι)
    (x : U.U i) (hx : x.val ∈ U.U j) :
    k.totalChange i j x.val =
      (k.totalD j ⟨x.val,hx⟩).toContinuousLinearMap.comp (k.totalD i x).symm.toContinuousLinearMap :=
  (k.transition_derivative hinv i j x hx).fderiv

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

/-- Tangent transition matrices depend holomorphically on the point on
every chart overlap. -/
theorem mdifferentiableAt_totalChange (hinv : k.InverseHolomorphic) (i j : ι)
    (x : U.U i) (hx : x.val ∈ U.U j) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, (B × V) →L[ℂ] (B × V)) (k.totalChange i j) x.val := by
  letI : CompleteSpace B := FiniteDimensional.complete ℂ B
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let e := k.chart i
  have hxS : x.val ∈ e.source := (k.source i).symm ▸ x.property
  have hxT := e.map_source hxS
  have inv := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hxT)
  have near : ∀ᶠ z in 𝓝 (e x.val), e.symm z ∈ U.U j :=
    inv ((U.U j).isOpen.mem_nhds ((e.left_inv hxS).symm ▸ hx))
  have hd : ∀ᶠ z in 𝓝 (e x.val), DifferentiableAt ℂ ((k.chart j) ∘ e.symm) z := by
    filter_upwards [near, e.open_target.mem_nhds hxT] with z hzj hzt
    have hzi : e.symm z ∈ U.U i := by
      change e.symm z ∈ ((U.U i : Opens X) : Set X)
      rw [← k.source i]
      exact e.map_target hzt
    have h := (k.transition_derivative hinv i j ⟨e.symm z,hzi⟩ hzj).differentiableAt
    change DifferentiableAt ℂ ((k.chart j) ∘ e.symm) (e (e.symm z)) at h
    rwa [e.right_inv hzt] at h
  exact (mdifferentiableAt_iff_differentiableAt.mpr
    (MultiComplexRegularity.differentiableAt_jacobian hd)).comp x.val
    (k.total_chart_derivative i x).mdifferentiableAt

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
