import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
open LieAlgebra
open scoped ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L}

/-- The Hermitian metric of the compact reduction at a point. -/
abbrev fiberInnerCore (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    InnerProductSpace.Core ℂ L where
  inner u v := fiberMetric P i z u v
  conj_inner_symm u v := (fiberMetric_symm P i z hz u v).symm
  re_inner_nonneg u := by
    by_cases hu : u = 0
    · subst u
      simp
    exact (fiberMetric_pos P i z hz u hu).le
  add_left u v w := by
    unfold fiberMetric
    rw [map_add, map_add, LinearMap.add_apply]
  smul_left u v c := by
    unfold fiberMetric
    rw [map_smulₛₗ, map_smul, LinearMap.smul_apply]
    rfl
  definite u hu := by
    by_contra hn
    have hp := fiberMetric_pos P i z hz u hn
    rw [hu] at hp
    exact lt_irrefl _ hp

/-- A single orthonormal basis computes the trace of every endomorphism.
The statement refers only to the original algebraic fiber. -/
theorem metric_trace_basis (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ L)) ℂ L,
      (∀ k l, fiberMetric P i z (b k) (b l) = if k = l then 1 else 0) ∧
      ∀ A : Module.End ℂ L, LinearMap.trace ℂ L A =
        ∑ k, fiberMetric P i z (b k) (A (b k)) := by
  let c := fiberInnerCore P i z hz
  let : NormedAddCommGroup L := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ L := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ L)
  let b := stdOrthonormalBasis ℂ L
  refine ⟨b.toBasis, ?_, ?_⟩
  · simp only [OrthonormalBasis.coe_toBasis]
    exact orthonormal_iff_ite.mp b.orthonormal
  · intro A
    simp only [OrthonormalBasis.coe_toBasis]
    exact LinearMap.trace_eq_sum_inner A b

theorem adjoint_trace_conj (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (A B : Module.End ℂ L)
    (h : ∀ u v, fiberMetric P i z v (A u) = fiberMetric P i z (B v) u) :
    LinearMap.trace ℂ L B = conj (LinearMap.trace ℂ L A) := by
  obtain ⟨b, _, hb⟩ := metric_trace_basis P i z hz
  rw [hb B, hb A, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h]
  exact fiberMetric_symm P i z hz _ _

theorem adjoint_trace_pos (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (A B : Module.End ℂ L)
    (h : ∀ u v, fiberMetric P i z v (A u) = fiberMetric P i z (B v) u) :
    0 ≤ (LinearMap.trace ℂ L (B * A)).re ∧
      ((LinearMap.trace ℂ L (B * A)).re = 0 → A = 0) := by
  obtain ⟨b, _, hb⟩ := metric_trace_basis P i z hz
  have he (k) : fiberMetric P i z (b k) ((B * A) (b k)) =
      fiberMetric P i z (A (b k)) (A (b k)) := by
    change fiberMetric P i z (b k) (B (A (b k))) = _
    rw [fiberMetric_symm P i z hz, ← h, ← fiberMetric_symm P i z hz]
  have hn (k) (_ : k ∈ Finset.univ) : 0 ≤ (fiberMetric P i z (A (b k)) (A (b k))).re := by
    by_cases hk : A (b k) = 0
    · simp [hk]
    exact (fiberMetric_pos P i z hz _ hk).le
  rw [hb (B * A)]
  simp_rw [he, Complex.re_sum]
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  intro ht
  apply b.ext
  intro k
  change A (b k) = 0
  by_contra hk
  exact (fiberMetric_pos P i z hz _ hk).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp ht k (Finset.mem_univ k))

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
