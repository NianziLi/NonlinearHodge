import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilEndomorphisms
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilDeterminant
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilHolConstant
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Constancy of the fiberwise characteristic polynomial -/

noncomputable section

open TopologicalSpace Topology Polynomial
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Evaluation of the characteristic polynomial as a scalar determinant. -/
theorem eval_end_charpoly (L : V →L[ℂ] V) (z : ℂ) :
    L.toLinearMap.charpoly.eval z =
      LinearMap.det (z • ContinuousLinearMap.id ℂ V - L).toLinearMap := by
  change L.toLinearMap.charpoly.eval z = LinearMap.det (z • (1 : V →ₗ[ℂ] V) - L.toLinearMap)
  rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one]

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Fintype ι]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

local notation "IC" => 𝓘(ℂ, ℂ)

/-- For each scalar, the determinant of the shifted endomorphism is a
global holomorphic function, hence constant on a compact connected curve. -/
theorem Hom.eval_charpoly_constant (F : CurveCover O J) {A : Bundle O V}
    [CompactSpace S] [ConnectedSpace S] (L : Hom A A) (z : ℂ) :
    ∃ c : ℂ, ∀ i s, s ∈ O i → (L.matrix i s).toLinearMap.charpoly.eval z = c := by
  simp_rw [eval_end_charpoly]
  let B (i : ι) (s : S) := z • ContinuousLinearMap.id ℂ V - L.matrix i s
  apply F.hol_constant (fun i s => LinearMap.det (B i s).toLinearMap)
  · intro i s hs
    have hd : MDifferentiableAt IC 𝓘(ℂ,V →L[ℂ] V) (B i) s :=
      mdifferentiableAt_const.sub ((L.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs))
    exact ((differentiable_end_det (B i s)).comp_mdifferentiableAt hd).mdifferentiableWithinAt
  · intro i j s hi hj
    have h : (A.T i j s).toLinearMap.comp (B i s).toLinearMap =
        (B j s).toLinearMap.comp (A.T i j s).toLinearMap := by
      apply LinearMap.ext
      intro w
      change A.T i j s (z • w - L.matrix i s w) =
        z • A.T i j s w - L.matrix j s (A.T i j s w)
      rw [map_sub, map_smul, L.comm i j s hi hj]
    apply mul_left_cancel₀ (A.det_ne_zero i j s hi hj)
    rw [← LinearMap.det_comp, h, LinearMap.det_comp, mul_comm]

/-- All fibers of a holomorphic bundle endomorphism have one common
monic characteristic polynomial, independent of both point and frame. -/
theorem end_charpoly (F : CurveCover O J) (A : Bundle O V)
    [CompactSpace S] [ConnectedSpace S] (a : EndAlgebra A) :
    ∃ p : Polynomial ℂ, p.Monic ∧
      ∀ i (s : (O i : Set S)), (a.val i s).toLinearMap.charpoly = p := by
  obtain ⟨L, hL⟩ := a.property
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨j, hj⟩ := F.covers x
  refine ⟨(L.matrix j x).toLinearMap.charpoly, LinearMap.charpoly_monic _, ?_⟩
  intro i s
  rw [← hL i s]
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).mono
  intro z _
  obtain ⟨c, hc⟩ := L.eval_charpoly_constant F z
  exact (hc i s s.property).trans (hc j x hj).symm

end NonlinearHodge.PaperGeometry.Weil.Remak
