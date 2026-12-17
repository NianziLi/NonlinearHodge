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

variable {g h : ℂ → L ≃ₗ[ℂ] L} {ζ : ℂ → ℂ} {r s : ℂ}

theorem parallel_columns_velocity (T : L ≃ₗ[ℂ] L) {a b c d : L}
    (hg : ∀ x, PlaneParts (fun w => g w x) z (-⁅a,g z x⁆) (-⁅b,g z x⁆))
    (hh : ∀ x, PlaneParts (fun w => h w x) (ζ z) (-⁅c,h (ζ z) x⁆) (-⁅d,h (ζ z) x⁆))
    (hu : ScalarBar (fun w => conj (ζ w)) z (conj r)) (hv : ScalarBar ζ z s) :
    let E := fun w => (h (ζ w)).symm.trans (T.trans (g w))
    ∀ x, DzAt (fun w => E w x) z (E z ⁅r • c + conj s • d,x⁆ - ⁅a,E z x⁆) ∧
      DbarAt (fun w => E w x) z (E z ⁅s • c + conj r • d,x⁆ - ⁅b,E z x⁆) := by
  intro E x
  have hm (v : L) := (hh v).pull hu hv
  let u := r • c + conj s • d
  let v := s • c + conj r • d
  have hd := inverse_frame_velocity (g := fun w => h (ζ w)) (z := z) (g₁ := -u) (g₂ := -v)
    (fun y => by
      have hx := hm y
      simp only [u,v,neg_lie,add_lie,smul_lie,smul_neg,neg_add] at hx ⊢
      exact ⟨hx.dz,hx.bar⟩) x
  simp only [neg_lie,map_neg,neg_neg] at hd
  have H := frame_velocity_apply (g := fun w => T.trans (g w))
    (a := fun y => -⁅a,g z (T y)⁆) (b := fun y => -⁅b,g z (T y)⁆)
    (fun y => ⟨(hg (T y)).dz,(hg (T y)).bar⟩) hd
  simp only [sub_eq_add_neg,add_comm] at H ⊢
  exact H

private theorem smooth_product (T : L ≃ₗ[ℂ] L)
    (hg : ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (g w x)) z)
    (hh : ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (h w x)) z)
    (x : L) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (g w (T (h w x)))) z := by
  let e := Module.finBasis ℂ L
  have he : (fun w => l (g w (T (h w x)))) =
      fun w => ∑ k, e.coord k (h w x) * l (g w (T (e k))) := by
    funext w
    simpa only [map_sum,map_smul,smul_eq_mul] using!
      congrArg (fun y => l (g w (T y))) (e.sum_repr (h w x)).symm
  rw [he]
  exact ContDiffAt.sum fun k _ => (hh x (e.coord k)).mul (hg _ l)

theorem parallel_columns_smooth (T : L ≃ₗ[ℂ] L)
    (hg : ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (g w x)) z ∧
      ContDiffAt ℝ ∞ (fun w => l ((g w).symm x)) z)
    (hh : ∀ x (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (h w x)) (ζ z) ∧
      ContDiffAt ℝ ∞ (fun w => l ((h w).symm x)) (ζ z))
    (hζ : ContDiffAt ℝ ∞ ζ z) (x : L) (l : L →ₗ[ℂ] ℂ) :
    let E := fun w => (h (ζ w)).symm.trans (T.trans (g w))
    ContDiffAt ℝ ∞ (fun w => l (E w x)) z ∧
      ContDiffAt ℝ ∞ (fun w => l ((E w).symm x)) z := by
  exact ⟨smooth_product (g := g) (h := fun w => (h (ζ w)).symm) T (fun x l => (hg x l).1)
    (fun x l => (hh x l).2.comp z hζ) x l,
    smooth_product (g := fun w => h (ζ w)) (h := fun w => (g w).symm) T.symm
      (fun x l => (hh x l).1.comp z hζ) (fun x l => (hg x l).2) x l⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
