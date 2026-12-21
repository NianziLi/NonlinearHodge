import NonlinearBKNMorphism.Examples.EllipticSections.Translation
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Counting sheets for holomorphic maps of the square elliptic curve

The area degree in Example 6.12 agrees with the number of points of
every fiber of a nonconstant holomorphic map. The count is the index
of the image of the period lattice, computed by the integral determinant.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square
namespace Shear

open Complex
open scoped Manifold

local notation "C" => 𝓘(ℂ, ℂ)
local notation "L" => (Fin 2 → ℤ)

/-- The period lattice in its basis 1, i. -/
def period : L →+ ℂ where
  toFun z := z 0 + (z 1 : ℂ) * I
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem period_injective : Function.Injective period := by
  intro z w h
  have h₀ := congrArg Complex.re h
  have h₁ := congrArg Complex.im h
  simp [period] at h₀ h₁
  exact (funext <| Fin.forall_fin_two.mpr ⟨h₀,h₁⟩)

theorem period_lattice (a : ℂ) : a ∈ lattice ↔ ∃ z : L, period z = a := by
  rw [lattice_iff]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    exact ⟨![m,n],Complex.ext (by simpa [period] using hm) (by simpa [period] using hn)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z 0,by simp [period]⟩,⟨z 1,by simp [period]⟩⟩

def periodMap (u : L) : L →ₗ[ℤ] L where
  toFun z := ![z 0 * u 0 - z 1 * u 1,z 0 * u 1 + z 1 * u 0]
  map_add' z w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a z := by ext i; fin_cases i <;> simp <;> ring

theorem periodMap_apply (u z : L) : period (periodMap u z) = period z * period u := by
  simp [period,periodMap]
  linear_combination (-(z 1 : ℂ) * u 1) * I_mul_I

theorem periodMap_det (u : L) :
    LinearMap.det (periodMap u) = (u 0)^2 + (u 1)^2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin 2)), Matrix.det_fin_two]
  simp [periodMap]
  ring

variable {u : L}

theorem periodMap_injective (hu : period u ≠ 0) : Function.Injective (periodMap u) := by
  intro z w h
  have e := congrArg period h
  rw [periodMap_apply,periodMap_apply] at e
  exact period_injective (mul_right_cancel₀ hu e)

theorem index_eq (hu : period u ≠ 0) :
    (Nat.card (L ⧸ (periodMap u).range) : ℝ) = ‖period u‖ ^ 2 := by
  have hc : (LinearMap.det (periodMap u)).natAbs = Nat.card (L ⧸ (periodMap u).range) :=
    Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ (periodMap_injective hu))
  rw [← hc,periodMap_det,Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by positivity)]
  simp [Complex.sq_norm,Complex.normSq_apply,period]
  ring

variable {ψ : Torus → Torus} {b : ℂ}

private theorem period_zero (z : L) : π (period z) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ((period_lattice _).mpr ⟨z,rfl⟩)

private theorem period_eq (x y : ℂ) : π x = π y ↔ ∃ z : L, period z = x-y :=
  (QuotientAddGroup.eq_iff_sub_mem (N := lattice)).trans (period_lattice _)

private def point (hu : period u ≠ 0) (e : ∀ z : ℂ, ψ (π z) = π (z * period u + b))
    (w : ℂ) (z : L) : {x // ψ x = π w} :=
  ⟨π ((w - b + period z) / period u),by
    rw [e,div_mul_cancel₀ _ hu,add_right_comm,sub_add_cancel,map_add,period_zero,add_zero]⟩

private theorem point_eq (hu : period u ≠ 0) (e : ∀ z : ℂ, ψ (π z) = π (z * period u + b))
    (w : ℂ) (x y : L) :
    point hu e w x = point hu e w y ↔
      (Submodule.Quotient.mk x : L ⧸ (periodMap u).range) = Submodule.Quotient.mk y := by
  rw [Subtype.ext_iff,Submodule.Quotient.eq,LinearMap.mem_range]
  change π _ = π _ ↔ _
  rw [period_eq,← sub_div,add_sub_add_left_eq_sub,← map_sub]
  exact exists_congr fun z =>
    (eq_div_iff hu).trans ((periodMap_apply u z).symm ▸ period_injective.eq_iff)

theorem fiber_equiv (hu : period u ≠ 0) (e : ∀ z : ℂ, ψ (π z) = π (z * period u + b))
    (w : ℂ) : Nonempty ((L ⧸ (periodMap u).range) ≃ {x // ψ x = π w}) := by
  let f : (L ⧸ (periodMap u).range) → {x // ψ x = π w} :=
    Quotient.lift (point hu e w) (fun x y h => (point_eq hu e w x y).mpr (Quotient.sound h))
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y
    refine Submodule.Quotient.induction_on _ x fun z => ?_
    refine Submodule.Quotient.induction_on _ y fun t => ?_
    exact (point_eq hu e w z t).mp
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := covering.surjective x
    rw [e,period_eq] at hx
    obtain ⟨z,hz⟩ := hx
    refine ⟨Submodule.Quotient.mk z,Subtype.ext ?_⟩
    change π ((w - b + period z) / period u) = π v
    congr 1
    rw [hz,div_eq_iff hu]
    ring

/-- No exceptional fibers are needed. The derivative of a nonconstant
holomorphic map of this elliptic curve is everywhere nonzero. -/
theorem count_fiber (hψ : MDifferentiable C C ψ) (hn : ¬ ∀ x y, ψ x = ψ y) (y : Torus) :
    slope ψ y ≠ 0 ∧
    Finite {x // ψ x = y} ∧
    areaDegree ψ = (Nat.card {x // ψ x = y} : ℝ) := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  obtain ⟨u,rfl⟩ := (period_lattice a).mp (slope_lattice e)
  have hu : period u ≠ 0 := fun h => hn ((flat_iff_constant hψ).mp ((flat_iff_slope e).mpr h))
  obtain ⟨w,rfl⟩ := covering.surjective y
  obtain ⟨F⟩ := fiber_equiv hu e w
  have hc : (Nat.card {x // ψ x = π w} : ℝ) = ‖period u‖ ^ 2 := by
    rw [← Nat.card_congr F,index_eq hu]
  rw [slope_eq e,areaDegree_eq e,hc]
  refine ⟨hu,Nat.finite_of_card_ne_zero ?_,rfl⟩
  intro h
  rw [h,Nat.cast_zero] at hc
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) hc.symm

/-- The half-degree formula expressed by the cardinality of any fiber.
The constant case is treated separately by the zero criterion. -/
theorem half_count (hψ : MDifferentiable C C ψ) (hn : ¬ ∀ x y, ψ x = ψ y)
    (l : ℝ) (y : Torus) :
    graphDegree ψ l = (Nat.card {x // ψ x = y} : ℝ) / 2 := by
  rw [degree_formula hψ,(count_fiber hψ hn y).2.2]

end Shear
end NonlinearBKNMorphism.Examples.Square
