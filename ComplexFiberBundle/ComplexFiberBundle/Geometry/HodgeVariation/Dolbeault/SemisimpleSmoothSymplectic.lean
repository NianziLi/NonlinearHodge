import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleNativeDifference
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleTangentComplex
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleThetaSmooth

/-! # Smoothness of the reconstructed symplectic lift

The intrinsic difference formula expresses this lift through the
Gauss–Manin splitting, the given holomorphic Higgs field, and the
original complex structures on the two tangent bundles.
-/

noncomputable section

open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 3200000

universe u v w

attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.LocallyMarked)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TB" => (ModelWithCorners.tangent IB)

include h

theorem symplectic_smooth_along {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace T] [ChartedSpace H T] {p : T} {f : T → D.total.carrier}
    {u : ∀ t, TangentSpace IB (D.projection (f t))}
    (hf : ContMDiffAt I IX ∞ f p)
    (hu : ContMDiffAt I TB ∞
      (fun t => (⟨D.projection (f t),u t⟩ : TangentBundle IB S.carrier)) p) :
    ContMDiffAt I TX ∞
      (fun t => (⟨f t,(a.descend (f t)).symplectic.val (u t)⟩ :
        TangentBundle IX D.total.carrier)) p := by
  have hθ := theta_smooth_along D hf hu
  have two := tangent_smul_smooth_along (M := D.total) (contMDiffAt_const (c := (2 : ℝ))) hθ
  have iu := tangent_I_smooth_along (M := S) (f := fun t => D.projection (f t)) (w := u) hu
  have gm := a.gm_smooth_along h (u := fun t => Complex.I • (show S.model from u t)) hf iu
  have neg := tangent_complex_smul_smooth_along (M := D.total) (-Complex.I) gm
  apply (tangent_sub_smooth_along (M := D.total) neg two).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  have eq := (a.laws (f t)).symplectic_apply (u t)
  rw [← neg_smul] at eq
  exact congrArg (fun v : D.total.model => (⟨f t,v⟩ : TangentBundle IX D.total.carrier)) eq

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
