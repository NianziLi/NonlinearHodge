import NonlinearBKNMorphism.Geometry.Correspondence.FactorDegree

/-!
# Horizontal lifts for the graph form

A base vector has many lifts to the source of a graph. Subtract the
component of its vertical displacement tangent to the graph. The result
projects to the same base vector and differs from the ambient horizontal
lift by the orthogonal representative of the normal class in §5.4.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

namespace GraphChart

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n) (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

omit [∀ x, (C.tangent x).HasOrthogonalProjection] in
/-- Test tangency using the actual differential of the map on the two
components of the vertical vector. -/
theorem vertical_mem_iff (x : X) (u : E x) :
    u ∈ C.tangent x ↔
      (C.verticalInclusion x u).2 = F.d x (C.verticalInclusion x u).1 := by
  have h := C.image x ((C.identify x).symm u)
  rw [LinearEquiv.apply_symm_apply, LinearMap.mem_graph_iff, Subtype.ext_iff, F.dv_val] at h
  exact h

/-- Normal representative of the displacement from the two unshifted
lifts in the product. -/
def normalPair (x : X) (r : B) : E x :=
  (C.tangent x)ᗮ.starProjection
    (C.pMap θ η H G x (H.lift x r) + C.qMap K x (H.lift x r))

theorem normalPair_mem (x : X) (r : B) :
    C.normalPair K θ η H G x r ∈ (C.tangent x)ᗮ :=
  (C.tangent x)ᗮ.starProjection_apply_mem _

/-- Correct the original lift by the first component of the tangential
projection. Its second component is then corrected by the chain rule. -/
def normalLift (x : X) (r : B) : RealT B V x :=
  H.lift x r - (C.verticalInclusion x ((C.tangent x).starProjection
    (C.pMap θ η H G x (H.lift x r) + C.qMap K x (H.lift x r)))).1

theorem normalLift_base (x : X) (r : B) :
    bundleD (B := B) (V := V) P.f x (C.normalLift K θ η H G x r) = r := by
  have vert (u : E x) : bundleD (B := B) (V := V) P.f x (C.verticalInclusion x u).1 = 0 :=
    ((C.identify x).symm u).1.property
  rw [normalLift, map_sub, H.base, vert, sub_zero]

theorem graph_normal_lift (x : X) (r : B) :
    (C.normalLift K θ η H G x r, F.d x (C.normalLift K θ η H G x r)) =
      ((H.unshift I θ).lift x r, (G.unshift K η).lift (F.map x) r) +
        C.verticalInclusion x (C.normalPair K θ η H G x r) := by
  let v := C.pMap θ η H G x (H.lift x r) + C.qMap K x (H.lift x r)
  let u := (C.tangent x).starProjection v
  have ht := (C.vertical_mem_iff x u).mp ((C.tangent x).starProjection_apply_mem _)
  have hg := C.graph_horizontal K θ η H G x (H.lift x r)
  rw [H.base, show graphVector F x (H.lift x r) = _ from F.d_graph x (H.lift x r)] at hg
  have hp : C.normalPair K θ η H G x r = v - u := by
    rw [normalPair, Submodule.starProjection_orthogonal]
    rfl
  rw [← hg, hp, map_sub, normalLift, map_sub]
  change (H.lift x r - (C.verticalInclusion x u).1,
    F.d x (H.lift x r) - F.d x (C.verticalInclusion x u).1) =
    (H.lift x r, F.d x (H.lift x r)) - C.verticalInclusion x v +
      (C.verticalInclusion x v - C.verticalInclusion x u)
  rw [← ht, sub_add_sub_cancel]
  rfl

/-- Projection is independent of the initial lift of a base direction. -/
theorem normalPair_at (x : X) (a : RealT B V x) :
    C.normalPair K θ η H G x (bundleD (B := B) (V := V) P.f x a) =
      (C.tangent x)ᗮ.starProjection (C.pMap θ η H G x a + C.qMap K x a) := by
  let r := bundleD (B := B) (V := V) P.f x a
  let u := C.pMap θ η H G x a + C.qMap K x a
  let v := C.pMap θ η H G x (H.lift x r) + C.qMap K x (H.lift x r)
  have ht : v - u ∈ C.tangent x := by
    have hg := C.graph_horizontal K θ η H G x a
    have hh := C.graph_horizontal K θ η H G x (H.lift x r)
    rw [H.base] at hh
    have he : (H.lift x r, F.d x (H.lift x r)) - C.verticalInclusion x v =
        (a, F.d x a) - C.verticalInclusion x u := by
      rw [← show graphVector F x a = _ from F.d_graph x a,
        ← show graphVector F x (H.lift x r) = _ from F.d_graph x (H.lift x r)]
      exact hh.trans hg.symm
    have hd : C.verticalInclusion x (v - u) =
        (H.lift x r, F.d x (H.lift x r)) - (a, F.d x a) := by
      rw [map_sub]
      rw [sub_eq_iff_eq_add.mp he]
      abel
    rw [C.vertical_mem_iff, hd, Prod.snd_sub, Prod.fst_sub, map_sub]
  change (C.tangent x)ᗮ.starProjection v = (C.tangent x)ᗮ.starProjection u
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, Submodule.starProjection_eq_self_iff.mpr ht, sub_self]

variable {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)

theorem normalPair_real (x : X) (j : Fin a) :
    C.normalPair K θ η H G x (b (P.f x) j) =
      realA (C.onBase K θ η H G b x j) := by
  rw [normalPair, map_add]
  simp only [realA, onBase, Components.normal, Components.proj,
    coeff, withLifts, Fin.addCases_left]
  rfl

theorem normalPair_imag (x : X) (j : Fin a) :
    C.normalPair K θ η H G x (Complex.I • b (P.f x) j) =
      imagA (C.onBase K θ η H G b x j) := by
  have h := C.normalPair_at K θ η H G x (I.J x (H.lift x (b (P.f x) j)))
  rw [I.base, H.base, C.pMap_rotate, C.qMap_rotate, ← sub_eq_add_neg, ← smul_sub] at h
  rw [h, map_smul, map_sub]
  simp only [imagA, onBase, Components.normal, Components.proj, coeff, withLifts, Fin.addCases_left]
  rfl

end GraphChart
end
end NonlinearBKNMorphism.Graphs
