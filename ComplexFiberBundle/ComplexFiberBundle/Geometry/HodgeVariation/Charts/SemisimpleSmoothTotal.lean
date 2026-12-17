import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleTangentSplitting
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleTotalComplex

/-! # Smoothness of the second complex structure on the total tangent

The total twist acts above the identity of the base tangent. Its horizontal
component changes from the flat splitting to its complex-linear part.
-/

noncomputable section

open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2300000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "TX" => (ModelWithCorners.tangent IX)

variable {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace T] [ChartedSpace H T] {p : T} {f : T → D.total.carrier}
  {b : ∀ t, TangentSpace 𝓘(ℝ,D.total.model) (f t)}

include h

theorem totalA_smooth
    (hb : ContMDiffAt I TX ∞ (fun t => (⟨f t,b t⟩ : TangentBundle IX D.total.carrier)) p) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,(a.descend (f t)).totalA (b t)⟩ :
      TangentBundle IX D.total.carrier)) p := by
  have hf := (tangent_smooth_along_iff (M := D.total) (f := f) (w := b)).mp hb |>.1
  have hM := a.locallyMarked h
  have hu := a.gm_complex_smooth hM (μ := fun t => proj (D := D) (f t) (b t)) hf
    (a.proj_smooth hM hb)
  have hv := a.A_smooth h (a.verticalPart_smooth hM hb)
  exact tangent_add_smooth_along (M := D.total)
    (w := fun t => ((a.descend (f t)).A ((a.descend (f t)).verticalPart (b t))).val) hu hv

theorem totalTwist_smooth
    (hb : ContMDiffAt I TX ∞ (fun t => (⟨f t,b t⟩ : TangentBundle IX D.total.carrier)) p) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,(a.laws (f t)).totalTwist (b t)⟩ :
      TangentBundle IX D.total.carrier)) p := by
  have hf := (tangent_smooth_along_iff (M := D.total) (f := f) (w := b)).mp hb |>.1
  have hM := a.locallyMarked h
  have hu := a.holPart_smooth hM (μ := fun t => proj (D := D) (f t) (b t)) hf
    (a.proj_smooth hM hb)
  have hv := a.twist_smooth h (a.verticalPart_smooth hM hb)
  exact tangent_add_smooth_along (M := D.total)
    (w := fun t => ((a.laws (f t)).twist ((a.descend (f t)).verticalPart (b t))).val) hu hv

theorem totalTwist_inverse_smooth
    (hb : ContMDiffAt I TX ∞ (fun t => (⟨f t,b t⟩ : TangentBundle IX D.total.carrier)) p) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,(a.laws (f t)).totalTwist.symm (b t)⟩ :
      TangentBundle IX D.total.carrier)) p := by
  have hf := (tangent_smooth_along_iff (M := D.total) (f := f) (w := b)).mp hb |>.1
  have hM := a.locallyMarked h
  let μ (t : T) := proj (D := D) (f t) (b t)
  have hp := a.proj_smooth hM hb
  have hu := a.holPart_smooth hM (μ := μ) hf hp
  let v (t : T) : NativeVertical D (f t) :=
    ⟨(show D.total.model from b t) -
        (show D.total.model from (nativeHolPart D (f t) (a.descend (f t)).gm).val (μ t)),by
      change proj (D := D) (f t) _ = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((nativeHolPart D (f t) (a.descend (f t)).gm).property (μ t)).symm⟩
  have hv : SmoothVerticalAt I f v p := tangent_sub_smooth_along (M := D.total) hb hu
  exact tangent_add_smooth_along (M := D.total)
    (w := fun t => ((a.laws (f t)).twist.symm (v t)).val)
    (a.gm_smooth_along hM (u := μ) hf hp) (a.twist_inverse_smooth h hv)

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
