import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleIntegrableAtlas

/-! # Real identification of the two complex atlases

The identity on points is a real diffeomorphism. Its derivative in the
preferred charts identifies the prescribed tangent endomorphism with the
complex structure of the new manifold.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.IntegrableAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1800000

universe u

attribute [local instance] Submersion.underlyingRealManifold

variable {M : ComplexManifold.{u}} {K : M.carrier → M.model →ₗ[ℝ] M.model}
  (a : IntegrableAtlas M K)

local notation "IM" => 𝓘(ℝ,M.model)
local notation "IA" => 𝓘(ℝ,a.manifold.model)

/-- Changing to the adapted complex charts preserves the real smooth structure. -/
def realDiffeomorph : Diffeomorph IM IA M.carrier a.manifold.carrier ∞ where
  toEquiv := Equiv.refl M.carrier
  contMDiff_toFun := by
    intro x
    let y : a.manifold.carrier := x
    let c := chartAt a.manifold.model y
    have hc : y ∈ c.source := mem_chart_source _ _
    have hi : ContMDiffAt IA IA ∞ c.symm (c y) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
    apply (hi.comp x (a.forward x x (a.mem x))).congr_of_eventuallyEq
    filter_upwards [(a.chart x).open_source.mem_nhds (a.mem x)] with z hz
    exact ((a.chart x).left_inv hz).symm
  contMDiff_invFun := by
    intro y
    let x : M.carrier := y
    let c := chartAt a.manifold.model y
    have hc : y ∈ c.source := mem_chart_source _ _
    have hf : ContMDiffAt IA IA ∞ c y :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
    have hi := a.inverse x _ ((a.chart x).map_source (a.mem x))
    apply (hi.comp y hf).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hc] with z hz
    exact (c.left_inv hz).symm

@[simp] theorem realDiffeomorph_apply (x : M.carrier) :
    a.realDiffeomorph x = (show a.manifold.carrier from x) := rfl

@[simp] theorem realDiffeomorph_symm_apply (y : a.manifold.carrier) :
    a.realDiffeomorph.symm y = (show M.carrier from y) := rfl

/-- The transition to the new tangent coordinates is exactly the derivative
of the prescribed chart centered at the point. -/
theorem realDiffeomorph_derivative (x : M.carrier) (v : M.model) :
    mfderiv IM IA a.realDiffeomorph x v = mfderiv IM IM (a.chart x) x v := by
  have hd := a.realDiffeomorph.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)
  have hx := mem_chart_source a.manifold.model (a.realDiffeomorph x)
  have dc := (mdifferentiable_chart (I := IA) (a.realDiffeomorph x)).mdifferentiableAt hx
  have h := mfderiv_comp_apply x dc hd v
  rw [mfderiv_chartAt_eq_tangentCoordChange hx] at h
  exact ((h.trans (tangentCoordChange_self (I := IA)
    (mem_extChartAt_source (a.realDiffeomorph x))))).symm

theorem realDiffeomorph_intertwines (x : M.carrier) (v : M.model) :
    mfderiv IM IA a.realDiffeomorph x (K x v) =
      Complex.I • (show a.manifold.model from mfderiv IM IA a.realDiffeomorph x v) := by
  rw [a.realDiffeomorph_derivative, a.realDiffeomorph_derivative]
  exact a.intertwine x x (a.mem x) v

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.IntegrableAtlas
