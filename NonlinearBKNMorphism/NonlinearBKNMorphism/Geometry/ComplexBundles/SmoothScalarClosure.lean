import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothHomModel

/-! # Smooth multiplication in the adapted tangent Hom model

The entries of a weighted section are products of the weight with the
original adapted matrix. The same identity applies after including the
vertical tangent bundle in the total tangent bundle.
-/

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B]
  (k : Atlas (E := E) (B := B) f U V)

/-- Smooth scalar multiplication in the actual adapted coordinate matrices of
the ambient tangent Hom bundle. -/
theorem smoothHom_smul (O : Opens X) (a : Section k.smoothHomForms O) (w : X → ℝ)
    (hw : ∀ i (x : O), x.val ∈ U.U i →
      ContDiffAt ℝ ∞ (fun z => w ((k.chart i).symm z)) (k.chart i x.val)) :
    (fun x : O => (w x.val : ℂ) • a.val x) ∈ k.smoothHomForms.regular O := by
  intro i x hx
  have h := (hw i x hx).smul (a.property i x hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [k.eventually_inverse_mem O i x.property hx,
    k.eventually_inverse_mem (U.U i) i hx hx] with z hO hU
  classical
  change k.ambientMatrix O (fun x : O => (w x.val : ℂ) • a.val x) i z =
    w ((k.chart i).symm z) • k.ambientMatrix O a.val i z
  simp only [ambientMatrix, dite_eq_left (And.intro hO hU), map_smul]
  exact IsScalarTower.algebraMap_smul (R := ℝ) ℂ (w ((k.chart i).symm z))
    (_ : B →L[ℂ] B × V)

/-- Applying the vertical inclusion commutes with each pointwise scalar.
Thus the same closure holds for sections of Hom(f*TS, ker df). -/
theorem verticalSmoothHom_smul (O : Opens X)
    (a : Section (verticalForms (E := E) (B := B) (f := f) k.smoothHomForms) O) (w : X → ℝ)
    (hw : ∀ i (x : O), x.val ∈ U.U i →
      ContDiffAt ℝ ∞ (fun z => w ((k.chart i).symm z)) (k.chart i x.val)) :
    (fun x : O => (w x.val : ℂ) • a.val x) ∈
      (verticalForms (E := E) (B := B) (f := f) k.smoothHomForms).regular O := by
  let b : Section k.smoothHomForms O :=
    ⟨toAmbient (E := E) (B := B) (f := f) O a.val, a.property⟩
  exact k.smoothHom_smul O b w hw

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
