import NonlinearBKNMorphism.Geometry.Energy.SemisimpleEnergy
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-! # The semiharmonic representative of the antiholomorphic correction -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {S V H K Z : Type*}
  [AddCommGroup S] [Module ℂ S] [Module ℝ S]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z]

/-- The antiholomorphic part of a real horizontal coefficient in a
holomorphic product chart, evaluated on the real base vector μ. -/
def antiholomorphicPart (L : S →ₗ[ℝ] V) (μ : S) : V :=
  (2 : ℂ)⁻¹ • (L μ + Complex.I • L (Complex.I • μ))

/-- The complex-linear horizontal coefficient in the same splitting. -/
def holomorphicPart (L : S →ₗ[ℝ] V) (μ : S) : V :=
  (2 : ℂ)⁻¹ • (L μ - Complex.I • L (Complex.I • μ))

theorem horizontal_minus_holomorphic (L : S →ₗ[ℝ] V) (μ : S) :
    L μ - holomorphicPart L μ = antiholomorphicPart L μ := by
  unfold holomorphicPart antiholomorphicPart
  module

/-- Formula for J_A on a harmonic representative (β,ψ), using the adjoint
between (0,1)- and (1,0)-forms. -/
def harmonicJ (adj : H ≃ₛₗ[starRingEnd ℂ] K) (r : H × K) : H × K :=
  (Complex.I • adj.symm r.2, -Complex.I • adj r.1)

/-- The adjoint formula for the Betti structure on harmonic
representatives is conjugate-linear with respect to multiplication by i. -/
theorem harmonicJ_smul_I (adj : H ≃ₛₗ[starRingEnd ℂ] K) (r : H × K) :
    harmonicJ adj (Complex.I • r) = (-Complex.I) • harmonicJ adj r := by
  apply Prod.ext
  · change Complex.I • adj.symm (Complex.I • r.2) = (-Complex.I) • (Complex.I • adj.symm r.2)
    rw [adj.symm.map_smulₛₗ,Complex.conj_I,smul_smul,smul_smul,mul_comm]
  · change (-Complex.I) • adj (Complex.I • r.1) = (-Complex.I) • ((-Complex.I) • adj r.1)
    rw [adj.map_smulₛₗ,Complex.conj_I]

/-- Infinitesimal gauge coboundaries for μ and iμ, as in CTW Lemma 5.12.
The first argument h is the (0,1) component Φμ/(2i), the representative
of the joint-moduli Higgs field. -/
def gaugeRhs (adj : H ≃ₛₗ[starRingEnd ℂ] K) (h : H) (r : H × K) : H × K :=
  (-Complex.I / 2) • (-adj.symm r.2 + h, adj r.1)

/-- The explicit coboundary connecting the harmonic representative of
J_A times the antiholomorphic correction to iΘ. -/
theorem ctW_coboundary (adj : H ≃ₛₗ[starRingEnd ℂ] K) (D : Z →ₗ[ℂ] H × K)
    (h : H) (r₁ r₂ : H × K) (ζ₁ ζ₂ : Z)
    (d₁ : D ζ₁ = gaugeRhs adj h r₁)
    (d₂ : D ζ₂ = gaugeRhs adj (Complex.I • h) r₂) :
    D (ζ₁ - Complex.I • ζ₂) =
      harmonicJ adj ((2 : ℂ)⁻¹ • (r₁ + Complex.I • r₂)) - Complex.I • (h,0) := by
  rw [map_sub, map_smul, d₁, d₂]
  apply Prod.ext <;> simp [gaugeRhs, harmonicJ, smul_add, smul_smul, mul_add, add_mul,
    mul_assoc, div_eq_mul_inv, ← smul_neg, Prod.smul_mk]
    <;> simp only [adj.map_smulₛₗ, adj.symm.map_smulₛₗ, map_inv₀, map_ofNat, map_mul, Complex.conj_I]
    <;> match_scalars <;> apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

/-- The computed infinitesimal gauge discrepancy vanishes in the actual
module quotient by im D''. -/
theorem ctW_gaugeClass (adj : H ≃ₛₗ[starRingEnd ℂ] K) (D : Z →ₗ[ℂ] H × K)
    (h : H) (r₁ r₂ : H × K) (ζ₁ ζ₂ : Z)
    (d₁ : D ζ₁ = gaugeRhs adj h r₁)
    (d₂ : D ζ₂ = gaugeRhs adj (Complex.I • h) r₂) :
    (LinearMap.range D).mkQ (harmonicJ adj ((2 : ℂ)⁻¹ • (r₁ + Complex.I • r₂))) =
      Complex.I • (LinearMap.range D).mkQ (h,0) := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  rw [← ctW_coboundary adj D h r₁ r₂ ζ₁ ζ₂ d₁ d₂]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

/-- The (0,1)-part of twisted reconstruction, after identifying the
gauge classes of the two harmonic representatives with vertical tangents.
Only this specific representative needs to carry the J_A action. -/
theorem dbar_twisted_reconstruction (L : S →ₗ[ℝ] V) (μ : S)
    (A : V →ₗ[ℝ] V) (hA : ∀ v, A (A v) = -v)
    (anti : ∀ v, A (Complex.I • v) = -(Complex.I • A v))
    (adj : H ≃ₛₗ[starRingEnd ℂ] K) (D : Z →ₗ[ℂ] H × K)
    (tangent : ((H × K) ⧸ LinearMap.range D) →ₗ[ℂ] V) (h : H) (r₁ r₂ : H × K) (ζ₁ ζ₂ : Z)
    (d₁ : D ζ₁ = gaugeRhs adj h r₁)
    (d₂ : D ζ₂ = gaugeRhs adj (Complex.I • h) r₂)
    (representative : A (antiholomorphicPart L μ) =
      tangent ((LinearMap.range D).mkQ (harmonicJ adj ((2 : ℂ)⁻¹ • (r₁ + Complex.I • r₂))))) :
    L μ - holomorphicPart L μ =
      Complex.I • A (tangent ((LinearMap.range D).mkQ (h,0))) := by
  rw [horizontal_minus_holomorphic]
  have hclass := ctW_gaugeClass adj D h r₁ r₂ ζ₁ ζ₂ d₁ d₂
  rw [hclass, map_smul] at representative
  calc
    antiholomorphicPart L μ = -A (A (antiholomorphicPart L μ)) := by rw [hA, neg_neg]
    _ = _ := by rw [representative, anti, neg_neg]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
