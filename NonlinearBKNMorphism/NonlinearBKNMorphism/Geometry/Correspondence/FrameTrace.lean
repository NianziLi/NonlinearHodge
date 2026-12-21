import NonlinearBKNMorphism.Geometry.Correspondence.GraphPullback

/-!
# Contracting a real two-form in two unitary graph frames

The real frames consist of the chosen complex frame and its rotations.
Orthogonal expansion in both frames proves the real trace identity.
The proof does not require smooth choices of the two frames.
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


include h in
theorem real_expansion (x : X) (v : RealT B V x) :
    ∑ i, ((g.source x).form (C.realFrame x i) v).re • C.realFrame x i = v := by
  have hj (i : Fin n) :
      ((g.source x).form (I.J x (C.frame x i)) v).re =
        ((g.source x).form (C.frame x i) v).im := by
    rw [(g.source x).symm, (g.source x).linear_I, (g.source x).symm v]
    simp
  rw [Fintype.sum_sum_type]
  simp only [realFrame, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hj]
  apply C.coordinates_injective g x
  funext j
  change (g.source x).form (C.frame x j) _ = (g.source x).form (C.frame x j) v
  rw [← Finset.sum_add_distrib]
  simp only [map_sum, map_add, map_smul, (g.source x).linear_I, h.orthonormal,
    Complex.real_smul]
  rw [Finset.sum_eq_single j]
  · simp [Complex.re_add_im]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

include h h' in
theorem real_trace_independent (x : X) (A : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ) :
    ∑ i, A (C.realFrame x i) (C.realFrame x i) =
    ∑ j, A (C'.realFrame x j) (C'.realFrame x j) := by
  calc
    _ = ∑ i, ∑ j, ((g.source x).form (C'.realFrame x j) (C.realFrame x i)).re *
          A (C'.realFrame x j) (C.realFrame x i) := by
      apply Finset.sum_congr rfl
      intro i _
      have he := congrArg (fun v => A v (C.realFrame x i))
        (C'.real_expansion h' x (C.realFrame x i))
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul] using he.symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have he := congrArg (A (C'.realFrame x j))
        (C.real_expansion h x (C'.realFrame x j))
      simp only [map_sum, map_smul, smul_eq_mul] at he
      rw [← he]
      apply Finset.sum_congr rfl
      intro i _
      rw [(g.source x).symm]
      simp

include h h' in
theorem diagonal_trace_independent (x : X) (A : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (hj : ∀ v, A (I.J x v) (I.J x v) = A v v) :
    ∑ i, A (C.frame x i) (C.frame x i) = ∑ j, A (C'.frame x j) (C'.frame x j) := by
  have he := C.real_trace_independent C' h h' x A
  simp only [Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, hj] at he
  linarith only [he]

include h h' in
theorem pull_trace_independent (x : X) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (ha : A.IsAlt) (L : RealT B V x →ₗ[ℝ] M) :
    ∑ i, A (L (C.frame x i)) (L (I.J x (C.frame x i))) =
    ∑ j, A (L (C'.frame x j)) (L (I.J x (C'.frame x j))) := by
  apply C.diagonal_trace_independent C' h h' x (A.compl₁₂ L (L.comp (I.J x)))
  intro v
  simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, I.square, map_neg]
  exact ha.neg _ _

include h h' in
theorem firstTrace_independent (A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ha : ∀ x, (A x).IsAlt) : C.firstTrace A = C'.firstTrace A :=
  funext fun x => C.pull_trace_independent C' h h' x (A x) (ha x) LinearMap.id

include h h' in
theorem secondTrace_independent (D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (hd : ∀ z, (D z).IsAlt) : C.secondTrace D = C'.secondTrace D :=
  funext fun x => C.pull_trace_independent C' h h' x (D (F.map x)) (hd _) (F.d x)

include h h' in
theorem basicTrace_independent (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hz : ∀ s, (ζ₁ s + ζ₂ s).IsAlt) : C.basicTrace ζ₁ ζ₂ = C'.basicTrace ζ₁ ζ₂ :=
  funext fun x => C.pull_trace_independent C' h h' x _ (hz (P.f x))
    (bundleD (B := B) (V := V) P.f x)

end
end NonlinearBKNMorphism.Graphs.GraphChart
