import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleFirstIntegral

/-! # Semisimple reconstruction with a holomorphic flat atlas

The projection and the flat horizontal charts on the reconstructed
Betti manifold are obtained from the smooth comparison data. This is
a statement on a given smooth locus. It does not identify the resulting
space with a separately constructed algebraic de Rham moduli space.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2100000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)

/-- A common label space provides horizontal holomorphic product charts
around all points. Their images are open subsets of products. -/
theorem VariationAtlas.betti_plaques :
    ∃ (Z : ComplexManifold.{u}) (P : PlaqueAtlas (a.bettiSpace h) S Z (a.bettiProjection h)),
      P.HorizontalFor (a.bettiLift h) ∧ P.Compatible := by
  have hl : ∃ Z : ComplexManifold.{u}, ∀ x : (a.bettiSpace h).carrier,
      Nonempty (FirstIntegral (X := a.bettiSpace h) (B := S) (f := a.bettiProjection h)
        (a.bettiLift h) Z x) := by
    cases isEmpty_or_nonempty D.total.carrier with
    | inl he => exact ⟨D.total,fun x => (he.false x).elim⟩
    | inr hn =>
      obtain ⟨o⟩ := hn
      exact ⟨labelSpace D o,fun x => a.betti_first_integral h o x⟩
  obtain ⟨Z,hZ⟩ := hl
  let P := plaques_of_firstIntegrals (X := a.bettiSpace h) (B := S)
    (Z := Z) (f := a.bettiProjection h) (a.bettiLift h)
    (a.bettiProjection h).holomorphic (fun x => (hZ x).some)
  exact ⟨Z,P.val,P.property,P.val.compatible_of_horizontalFor _ P.property⟩

/-- Conditional geometric version of Theorems 1.16 and 6.32 for the
semisimple case. The lift in the complex atlas is the differential
transport of the lift reconstructed by the twisted equations. -/
theorem theorem_1_16_semisimple_of_atlas :
    SmoothReconstruction a ∧
    Function.Surjective (a.bettiProjection h) ∧
    (∀ x : (a.bettiSpace h).carrier, Function.Surjective
      (mfderiv 𝓘(ℂ,(a.bettiSpace h).model) 𝓘(ℂ,S.model) (a.bettiProjection h) x)) ∧
    (∀ x μ, (a.bettiAtlas h).change x ((a.descend x).gm.val μ) = (a.bettiLift h x).val μ) ∧
    (∀ x (v : D.total.model), (a.bettiAtlas h).change x ((a.descend x).totalA v) =
      Complex.I • (a.bettiAtlas h).change x v) ∧
    ∃ (Z : ComplexManifold.{u}) (P : PlaqueAtlas (a.bettiSpace h) S Z (a.bettiProjection h)),
      P.HorizontalFor (a.bettiLift h) ∧ P.Compatible :=
  ⟨theorem_6_32_semisimple_of_atlas a h,a.bettiProjection_surjective h,a.betti_submersion h,
    a.transport_gm h,(a.bettiAtlas h).realDiffeomorph_intertwines,a.betti_plaques h⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
