import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleSmoothFlat
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleBracketProjection
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleHorizontalGerm

/-! # Vanishing of the Gauss–Manin curvature on the actual tangent bundle -/

noncomputable section

open Filter VectorField
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2800000

universe u v w

attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.LocallyMarked) {x : D.total.carrier}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "TB" => (ModelWithCorners.tangent IB)

include h

theorem projection_smooth (x : D.total.carrier) : ContMDiffAt IX IB ∞ D.projection x := by
  obtain ⟨i,hi,M,hm⟩ := h x
  have hx := hm.self_of_nhds.1
  apply (contMDiffAt_fst.comp x (M.forward x hx)).congr_of_eventuallyEq
  filter_upwards [M.chart.open_source.mem_nhds hx] with y hy
  exact (M.over y hy).symm

/-- Horizontal lifting commutes with the manifold Lie bracket.
The two vector fields need only be smooth at the base point. -/
theorem gm_bracket {u v : ∀ s : S.carrier, TangentSpace IB s}
    (hu : ContMDiffAt IB TB ∞ (fun s => (u s : TangentBundle IB S.carrier)) (D.projection x))
    (hv : ContMDiffAt IB TB ∞ (fun s => (v s : TangentBundle IB S.carrier)) (D.projection x)) :
    mlieBracket IX (a.liftField u) (a.liftField v) x =
      a.liftField (mlieBracket IB u v) x := by
  letI : CompleteSpace D.total.model := FiniteDimensional.complete ℂ D.total.model
  letI : CompleteSpace S.model := FiniteDimensional.complete ℂ S.model
  have proj := mlieBracket_projection
    (f := D.projection) (x := x) (a := a.liftField u) (b := a.liftField v) (u := u) (v := v)
    ((a.projection_smooth h x).of_le (show 2 ≤ (∞ : WithTop ℕ∞) from WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))))
    ((a.liftField_smooth h hu).mdifferentiableAt (by simp))
    ((a.liftField_smooth h hv).mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
    (Eventually.of_forall (a.liftField_projects u)) (Eventually.of_forall (a.liftField_projects v))
  obtain ⟨μ,hμ⟩ := a.bracket_is_horizontal h hu hv
  have over : mfderiv IX IB D.projection x ((a.descend x).gm.val μ) = μ := by
    rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)).mfderiv]
    exact (a.descend x).gm.property μ
  rw [← hμ,over] at proj
  exact hμ.symm.trans (congrArg (a.descend x).gm.val proj)

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
