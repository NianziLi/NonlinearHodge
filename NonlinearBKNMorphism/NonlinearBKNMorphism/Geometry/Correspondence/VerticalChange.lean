import NonlinearBKNMorphism.Geometry.Correspondence.FrameTrace

/-!
# Changes of vertical realization

Isometry of both identifications with the same product metric gives an
isometry between the two Hermitian target spaces. Orthogonal projection
onto the tangent space of the graph intertwines this isometry.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open MeasureTheory

namespace NonlinearBKNMorphism.Graphs.GraphChart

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

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E E' : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
  (C : GraphChart F I E n) (C' : GraphChart F I E' n)
  {g : GraphMetric P Q I} (h : C.IsUnitaryFor g) (h' : C'.IsUnitaryFor g)


def changeVertical (x : X) : E x ≃ₗ[ℝ] E' x :=
  (C.identify x).symm.trans (C'.identify x)

theorem change_identify (x : X) (v) :
    C.changeVertical C' x (C.identify x v) = C'.identify x v := by
  simp [changeVertical]

theorem change_I (x : X) (a : E x) :
    C.changeVertical C' x (Complex.I • a) = Complex.I • C.changeVertical C' x a := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (C.identify x).surjective a
  rw [← C.complex, change_identify, change_identify, C'.complex]

theorem change_half (x : X) (a : E x) :
    C.changeVertical C' x ((2 : ℂ)⁻¹ • a) = (2 : ℂ)⁻¹ • C.changeVertical C' x a := by
  have he : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [he, Complex.coe_smul, Complex.coe_smul, map_smul]

include h h' in
theorem change_inner (x : X) (a b : E x) :
    inner ℂ (C.changeVertical C' x a) (C.changeVertical C' x b) = inner ℂ a b := by
  obtain ⟨a,rfl⟩ := (C.identify x).surjective a
  obtain ⟨b,rfl⟩ := (C.identify x).surjective b
  rw [change_identify, change_identify, h.isometric, h'.isometric]

theorem change_tangent (x : X) (a : E x) :
    C.changeVertical C' x a ∈ C'.tangent x ↔ a ∈ C.tangent x := by
  obtain ⟨a,rfl⟩ := (C.identify x).surjective a
  rw [change_identify, C.image, C'.image]

variable [∀ x, (C.tangent x).HasOrthogonalProjection]
    [∀ x, (C'.tangent x).HasOrthogonalProjection]

include h h' in
theorem change_projection (x : X) (a : E x) :
    (C'.tangent x).starProjection (C.changeVertical C' x a) =
      C.changeVertical C' x ((C.tangent x).starProjection a) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (C.change_tangent C' x _).mpr ((C.tangent x).starProjection_apply_mem _)
  · intro w hw
    obtain ⟨b,rfl⟩ := (C.changeVertical C' x).surjective w
    rw [← map_sub, C.change_inner C' h h']
    exact Submodule.starProjection_inner_eq_zero _ _ ((C.change_tangent C' x _).mp hw)

include h h' in
theorem change_projected_norm (x : X) (a : E x) :
    ‖(C'.tangent x).starProjection (C.changeVertical C' x a)‖ ^ 2 =
      ‖(C.tangent x).starProjection a‖ ^ 2 := by
  rw [C.change_projection C' h h']
  simpa only [inner_self_eq_norm_sq] using congrArg (@RCLike.re ℂ _)
    (C.change_inner C' h h' x ((C.tangent x).starProjection a)
      ((C.tangent x).starProjection a))

variable (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

/-- The four entries as functions of an arbitrary real tangent before
selecting any frame direction. -/
def atVector (x : X) (a : RealT B V x) : Components (E x) :=
  let r := bundleD (B := B) (V := V) P.f x a
  let u := C.identify x (F.graphDu H G x a)
  let v := C.identify x (F.graphDu H G x (I.J x a))
  let q := C.identify x (0, F.dbar I K x a)
  let t := C.identify x (θ.theta x r, η.theta (F.map x) r)
  ⟨(2 : ℂ)⁻¹ • (u - Complex.I • v) + t, q, t, q - (2 : ℂ)⁻¹ • (u + Complex.I • v)⟩

omit [∀ x, (C.tangent x).HasOrthogonalProjection] [∀ x, (C'.tangent x).HasOrthogonalProjection] in
theorem coeff_atVector (x : X) (i : Fin n) :
    C.coeff K θ η H G x i = C.atVector K θ η H G x (C.frame x i) := rfl

include h h' in
theorem correction_change (x : X) (a : RealT B V x) :
    (C.atVector K θ η H G x a).correction (C.tangent x) =
      (C'.atVector K θ η H G x a).correction (C'.tangent x) := by
  simp only [Components.correction, ← C.change_projected_norm C' h h' x]
  simp only [atVector, map_add, map_sub, change_half, change_I, change_identify]


end
end NonlinearBKNMorphism.Graphs.GraphChart
