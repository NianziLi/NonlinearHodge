import NonlinearBKNMorphism.Geometry.DolbeaultOperators.HolomorphicKernel
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion

/-! # The Dolbeault kernel in bundle frames

Recover holomorphicity of a section from the real differentiability of its
local matrix and the vanishing of its Dolbeault derivative. An auxiliary
linear projection allows the component tests to detect only vertical maps:
the horizontal block of such maps is identically zero.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Topology Manifold

namespace NonlinearHodge.PaperGeometry.HolomorphicKernel

open CoverDolbeault SplittingCochains

universe u

variable {X : TopCat.{u}} {S E B : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {ι A : Type*} {C : OpenCover X ι} {f : X → S}
  {W T P : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
  {G H : X → Type u} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]

variable (J : CoordinateTests (E := E) C W T A G)
  (frames : HolomorphicFrames.Frames C (Ambient (E := E) (B := B) f) W)
  {M : Forms (Ambient (E := E) (B := B) f)} {Q : Forms G} {Z : Forms H}

/-- The full local matrix of a coefficient, extended by zero. -/
def coordinateMatrix (U : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) U)
    (i : ι) (z : T) : W := by
  classical
  let x := (J.chart i).symm z
  exact if h : x ∈ U ∧ x ∈ C.U i then
    frames.coord i ⟨x, h.2⟩
      ((toAmbient (E := E) (B := B) (f := f) U s.val) ⟨x, h.1⟩)
  else 0

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T] in
theorem component_coordinateMatrix (U : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) U)
    (i : ι) (a : A) :
    J.component i a ∘ coordinateMatrix J frames U s i = coefficient J frames U s i a := by
  funext z
  classical
  simp only [coordinateMatrix, coefficient, Function.comp_apply]
  split <;> simp_all

theorem regular_of_dbar_eq_zero
    (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q Z)
    (law : CoordinateLaw J frames D)
    (forward : ∀ i (x : C.U i),
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,T) (J.chart i) x.val)
    (projection : ι → W →L[ℂ] P)
    (detect : ∀ i (w : W), projection i w = 0 →
      (∀ a, J.component i a w = 0) → w = 0)
    (U : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) U)
    (smooth : ∀ i (x : U), x.val ∈ C.U i →
      DifferentiableAt ℝ (coordinateMatrix J frames U s i) (J.chart i x.val))
    (vertical : ∀ i, projection i ∘ coordinateMatrix J frames U s i = 0)
    (h : D.d0 U s = 0) :
    HolomorphicFrames.Regular (E := E) frames
      (toAmbient (E := E) (B := B) (f := f) U s.val) := by
  intro x i hi
  let w := coordinateMatrix J frames U s i
  have hd : LocalDolbeault.dbar w (J.chart i x.val) = 0 := by
    ext v
    apply detect i
    · have hb := LocalDolbeault.dbar_holomorphic_comp
        (projection i).differentiableAt (smooth i x hi) v
      rw [vertical i, LocalDolbeault.dbar_eq_zero_of_differentiableAt
        (show DifferentiableAt ℂ (0 : T → P) (J.chart i x.val) from differentiableAt_const _),
        ContinuousLinearMap.zero_apply, (projection i).fderiv] at hb
      exact hb.symm
    · intro a
      have hb := LocalDolbeault.dbar_holomorphic_comp
        (J.component i a).differentiableAt (smooth i x hi) v
      rw [component_coordinateMatrix, (J.component i a).fderiv] at hb
      rw [← hb, ← law U s i x hi a v, h]
      exact map_zero _
  have hol := LocalDolbeault.differentiableAt_of_dbar_eq_zero (smooth i x hi) hd
  refine ⟨w ∘ J.chart i, ?_, U ⊓ C.U i, ⟨x.property, hi⟩, inf_le_left, inf_le_right, ?_⟩
  · exact MDifferentiableAt.comp x.val (mdifferentiableAt_iff_differentiableAt.mpr hol)
      (forward i ⟨x.val, hi⟩)
  · intro y
    classical
    have hy : y.val ∈ (J.chart i).source := (J.source i).symm ▸ y.property.2
    have hy' := (J.chart i).left_inv hy
    have evaluate (z : X) (hz : z ∈ U ∧ z ∈ C.U i) :
        (if h : z ∈ U ∧ z ∈ C.U i then
          frames.coord i ⟨z, h.2⟩
            ((toAmbient (E := E) (B := B) (f := f) U s.val) ⟨z, h.1⟩)
          else 0) =
        frames.coord i ⟨z, hz.2⟩
          ((toAmbient (E := E) (B := B) (f := f) U s.val) ⟨z, hz.1⟩) := dif_pos hz
    have hz : (J.chart i).symm (J.chart i y.val) ∈ U ∧
        (J.chart i).symm (J.chart i y.val) ∈ C.U i := hy'.symm ▸ y.property
    refine (evaluate _ hz).trans ?_
    generalize (J.chart i).symm (J.chart i y.val) = z at hz hy' ⊢
    subst z
    rfl

end NonlinearHodge.PaperGeometry.HolomorphicKernel
