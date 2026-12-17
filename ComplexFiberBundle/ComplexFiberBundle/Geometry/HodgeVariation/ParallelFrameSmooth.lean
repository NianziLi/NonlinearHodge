import ComplexFiberBundle.Geometry.HodgeVariation.ParallelPlaneVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open Complex LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {z : ℂ}

variable {g : ℂ → L ≃ₗ[ℂ] L} {p q : ℂ → L}

private theorem frame_bilinear {n : ℕ}
    (hp : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ n (fun w => l (p w)) z)
    (hg : ∀ v (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ n (fun w => l (g w v)) z)
    (v : L) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ n (fun w => l ⁅p w,g w v⁆) z ∧
    ContDiffAt ℝ n (fun w => l (g w ⁅p w,v⁆)) z := by
  let e := Module.finBasis ℂ L
  have h₁ : (fun w => l ⁅p w,g w v⁆) = fun w => ∑ k, e.coord k (p w) * l ⁅e k,g w v⁆ := by
    funext w
    simpa only [sum_lie,smul_lie,map_sum,map_smul,smul_eq_mul] using!
      congrArg (fun u => l ⁅u,g w v⁆) (e.sum_repr (p w)).symm
  have h₂ : (fun w => l (g w ⁅p w,v⁆)) = fun w => ∑ k, e.coord k (p w) * l (g w ⁅e k,v⁆) := by
    funext w
    simpa only [sum_lie,smul_lie,map_sum,map_smul,smul_eq_mul] using!
      congrArg (fun u => l (g w ⁅u,v⁆)) (e.sum_repr (p w)).symm
  rw [h₁,h₂]
  exact ⟨ContDiffAt.sum fun k _ => (hp (e.coord k)).mul
      (hg v (l.comp (bracketLin L (e k)))),
    ContDiffAt.sum fun k _ => (hp (e.coord k)).mul (hg _ l)⟩

omit [FiniteDimensional ℂ L] in
private theorem frame_regularity {u v : ℂ → L → L}
    (hd : ∀ᶠ w in 𝓝 z, ∀ x, PlaneParts (fun t => g t x) w (u w x) (v w x))
    (hs : ∀ n : ℕ, (∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ n (fun w => l (g w x)) z) →
      ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ n (fun w => l (u w x)) z ∧
        ContDiffAt ℝ n (fun w => l (v w x)) z) :
    ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (g w x)) z := by
  suffices h : ∀ n : ℕ, ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ n (fun w => l (g w x)) z from
    fun x l => contDiffAt_infty.mpr fun n => h n x l
  intro n
  induction n with
  | zero =>
    intro x l
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,hd,fun _ h => (h x l).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro x l
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun w => planeDerivative (l (u w x)) (l (v w x)),⟨_,hd,fun _ h => h x l⟩,?_⟩
    obtain ⟨h₁,h₂⟩ := hs n ih x l
    exact (h₁.smul contDiffAt_const).add (h₂.smul contDiffAt_const)

/-- Parallel columns and their dual frame are smooth. Differentiate the
inverse identity before bootstrapping both systems of first derivatives. -/
theorem parallel_frame_smooth
    (hp : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (p w)) z)
    (hq : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (q w)) z)
    (hd : ∀ᶠ w in 𝓝 z, ∀ x, PlaneParts (fun t => g t x) w (-⁅p w,g w x⁆) (-⁅q w,g w x⁆)) :
    ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (g w x)) z ∧
      ContDiffAt ℝ ∞ (fun w => l ((g w).symm x)) z := by
  have h' : ∀ᶠ w in 𝓝 z, ∀ x, PlaneParts (fun t => (g t).symm x) w
      ((g w).symm ⁅p w,x⁆) ((g w).symm ⁅q w,x⁆) := by
    filter_upwards [hd] with w hw
    intro x
    have hh := inverse_frame_velocity (g := g) (z := w) (g₁ := -p w) (g₂ := -q w)
      (fun v => by rw [neg_lie,neg_lie]; exact ⟨(hw v).dz,(hw v).bar⟩) x
    simp only [neg_lie,map_neg,neg_neg] at hh
    exact plane_of_dz_bar hh.1 hh.2
  intro x l
  refine ⟨frame_regularity (g := g) (u := fun w a => -⁅p w,g w a⁆)
    (v := fun w a => -⁅q w,g w a⁆) hd ?_ x l,frame_regularity (g := fun w => (g w).symm)
      (u := fun w a => (g w).symm ⁅p w,a⁆)
      (v := fun w a => (g w).symm ⁅q w,a⁆) h' ?_ x l⟩
  · intro n h v a
    simp only [map_neg]
    exact ⟨(frame_bilinear (fun l => contDiffAt_infty.mp (hp l) n) h v a).1.neg,
      (frame_bilinear (fun l => contDiffAt_infty.mp (hq l) n) h v a).1.neg⟩
  · intro n h v a
    exact ⟨(frame_bilinear (fun l => contDiffAt_infty.mp (hp l) n) h v a).2,
      (frame_bilinear (fun l => contDiffAt_infty.mp (hq l) n) h v a).2⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
