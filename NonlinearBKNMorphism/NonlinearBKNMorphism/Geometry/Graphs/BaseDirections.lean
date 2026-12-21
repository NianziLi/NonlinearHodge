import NonlinearBKNMorphism.Geometry.Graphs.Coefficients
import NonlinearBKNMorphism.Geometry.Correspondence.Degree

/-!
# Graph tests on the base alone

Fix a complex basis of the base. The normal equations can be checked
on its real lifts. A different lift changes the tangent by a vertical
vector, on which the antilinear differential is zero by fiberwise
holomorphicity. In particular the variation argument in Theorem 6.10
needs no dummy directions in the base bivector.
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

namespace GraphChart

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n) (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)


variable {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)

/-- Retain the generating frame and adjoin the lifts on which we take
the fiberwise variation. -/
def withLifts : GraphChart F I E (a + n) where
  frame x := Fin.addCases (fun i => H.lift x (b (P.f x) i)) (C.frame x)
  spans := by
    intro x
    apply top_unique
    rw [← C.spans x]
    apply Submodule.span_mono
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · left
      exact ⟨Fin.natAdd a i, by simp⟩
    · right
      exact ⟨Fin.natAdd a i, by simp⟩
  identify := C.identify
  complex := C.complex
  tangent := C.tangent
  image := C.image

omit [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S] in
private theorem test_base {R : Type*} [AddCommGroup R] [Module ℝ R]
    (s : S) (f : B →ₗ[ℝ] R) (hr : ∀ i, f (b s i) = 0)
    (hi : ∀ i, f (Complex.I • b s i) = 0) (v : B) : f v = 0 := by
  conv_lhs => rw [← (b s).sum_repr v, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h (z : ℂ) : z • b s i = z.re • b s i + z.im • (Complex.I • b s i) := by
    calc
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • b s i := by rw [Complex.re_add_im]
      _ = _ := by
        rw [add_smul, mul_smul, ← IsScalarTower.algebraMap_smul ℂ z.re,
          ← IsScalarTower.algebraMap_smul ℂ z.im]
        rfl
  rw [h, map_add, map_smul, map_smul, hr, hi, smul_zero, smul_zero, add_zero]

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

/-- Normal contributions to the fiber integrals, indexed by the dimension of S. -/
def onBase (x : X) (i : Fin a) : Components (E x) :=
  ((C.withLifts H b).coeff K θ η H G x (i.castAdd n)).normal (C.tangent x)

theorem flat_onBase (hf : F.FiberwiseHolomorphic) (h : F.IsFlat H G) :
    Frame.Flat (C.onBase K θ η H G b) := by
  let _ : ∀ x, ((C.withLifts H b).tangent x).HasOrthogonalProjection := fun x => inferInstanceAs
    ((C.tangent x).HasOrthogonalProjection)
  exact fun x i => ((C.withLifts H b).flat_iff K θ η H G hf).mp h x (i.castAdd n)

theorem higgs_of_onBase (hf : F.FiberwiseHolomorphic)
    (h : Frame.Higgs (C.onBase K θ η H G b)) : F.IsHiggs I K θ η := by
  let _ : ∀ x, ((C.withLifts H b).tangent x).HasOrthogonalProjection :=
    fun x => inferInstanceAs ((C.tangent x).HasOrthogonalProjection)
  have key (x : X) (i : Fin a) :
      F.dbar I K x (H.lift x (b (P.f x) i)) = 0 ∧
      F.thetaNormal θ η x (b (P.f x) i) = 0 := by
    have hh := ((C.withLifts H b).normal_higgs K θ η H G x (i.castAdd n)).mp (h x i)
    simpa only [withLifts, Fin.addCases_left, H.base] using hh
  constructor
  · rw [← F.dbar_zero_iff]
    intro x v
    let p := bundleD (B := B) (V := V) P.f x
    let l := (2 : ℝ)⁻¹ • (F.d x + (K.J (F.map x)).comp ((F.d x).comp (I.J x)))
    have hd (u : RealT B V x) : F.dbar I K x u = 0 ↔ l u = 0 := Subtype.ext_iff
    have desc (u w : RealT B V x) (he : p u = p w) : l u = l w := by
      rw [← sub_eq_zero, ← map_sub]
      let z : verticalSpace B V P.f x := ⟨u - w, LinearMap.mem_ker.mpr
        (show p (u - w) = 0 by rw [map_sub, he, sub_self])⟩
      change l z.val = 0
      have hv : F.d x (I.J x z.val) = K.J (F.map x) (F.d x z.val) := by
        rw [I.vertical, ← F.dv_val, hf, ← K.vertical, F.dv_val]
      simp only [l, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
        hv, K.square, add_neg_cancel, smul_zero]
    have hJ (i : Fin a) : l (H.lift x (Complex.I • b (P.f x) i)) = 0 := by
      rw [desc _ (I.J x (H.lift x (b (P.f x) i))) (by simp [p, I.base, H.base]),
          ← hd, F.dbar_antilinear, (key x i).1, map_zero, neg_zero]
    rw [hd, desc v (H.lift x (p v)) (by simp [p, H.base])]
    exact test_base b (P.f x) (l.comp (H.lift x)) (fun i => (hd _).mp (key x i).1) hJ _
  · intro x v
    let m := η.theta (F.map x) - (F.dv x).comp (θ.theta x)
    have hi (i : Fin a) : m (Complex.I • b (P.f x) i) = 0 := by
      change F.thetaNormal θ η x _ = 0
      rw [F.thetaNormal_linear θ η hf, (key x i).2, map_zero]
    exact (sub_eq_zero.mp (test_base b (P.f x) m (fun i => (key x i).2) hi v)).symm

end GraphChart
end
end NonlinearBKNMorphism.Graphs
