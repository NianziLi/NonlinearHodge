import NonlinearBKNMorphism.Geometry.Correspondence.RegularRepresentations
import NonlinearBKNMorphism.Geometry.FlatBundles.ClosedFiberEquivarianceLocus
import NonlinearBKNMorphism.Geometry.Correspondence.CompactTangents
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Polynomial coefficients of a holomorphic projective representation

The representative matrices need not vary continuously.  Their common
scalar factors cancel in conjugation, and local holomorphic lifts give
the holomorphicity of the resulting linear representation.
-/

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open AffineCoordinates Equivariance
open scoped Topology
open Filter

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I : Type} [Fintype I] {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}

/-- A projective action with local holomorphic lifts along every holomorphic
plot.  No continuous choice of global representatives is required. -/
structure PlotRepresentation (L : ReductiveOfKahlerType K) (I : Type) [Fintype I] where
  matrix : L.G.Points → (I → ℂ) ≃ₗ[ℂ] (I → ℂ)
  product : ∀ g h, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, matrix (g*h) v = a • matrix g (matrix h v)
  localLift : ∀ (d : ℕ) (p : (Fin d → ℂ) → L.G.Points),
    Differentiable ℂ (L.G.coord ∘ p) → ∀ z : Fin d → ℂ,
    ∃ M : (Fin d → ℂ) → (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
      DifferentiableAt ℂ (fun t => (M t).toLinearMap.toContinuousLinearMap) z ∧
      ∀ᶠ t in 𝓝 z, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, M t v = a • matrix (p t) v

namespace PlotRepresentation

local notation "E" => (I → ℂ)
local notation "EndE" => ((I → ℂ) →L[ℂ] (I → ℂ))

private def conjOp (R : E ≃ₗ[ℂ] E) (A : EndE) : EndE :=
  R.toLinearMap.toContinuousLinearMap * A * R.symm.toLinearMap.toContinuousLinearMap

private theorem conjOp_apply (R : E ≃ₗ[ℂ] E) (A : EndE) (v : E) :
    conjOp R A v = R (A (R.symm v)) := rfl

private theorem conjOp_scalar {R S : E ≃ₗ[ℂ] E} {a : ℂ}
    (h : ∀ v, R v = a • S v) (A : EndE) : conjOp R A = conjOp S A := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := R.surjective v
  rw [conjOp_apply,conjOp_apply,R.symm_apply_apply,h,h w,map_smul,
    S.symm_apply_apply,map_smul,map_smul]

private theorem conjOp_comp (R S : E ≃ₗ[ℂ] E) (A : EndE) :
    conjOp (S.trans R) A = conjOp R (conjOp S A) := rfl

private theorem conjOp_inj (R : E ≃ₗ[ℂ] E) : Function.Injective (conjOp R) := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro v
  have e := DFunLike.congr_fun h (R v)
  rw [conjOp_apply,conjOp_apply,R.symm_apply_apply] at e
  exact R.injective e

variable (r : PlotRepresentation L I)

private theorem conj_mul (g h : L.G.Points) (A : EndE) :
    conjOp (r.matrix (g*h)) A = conjOp (r.matrix g) (conjOp (r.matrix h) A) := by
  obtain ⟨a,_,ha⟩ := r.product g h
  exact (conjOp_scalar (S := (r.matrix h).trans (r.matrix g)) ha A).trans
    (conjOp_comp _ _ _)

/-- Conjugation removes the projective multiplier. -/
def adjointRep : L.G.Points →* Module.End ℂ EndE where
  toFun g :=
    { toFun := conjOp (r.matrix g)
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        simp only [conjOp_apply,add_apply,map_add]
      map_smul' := by
        intro a A
        apply ContinuousLinearMap.ext
        intro v
        simp only [conjOp_apply,smul_apply,map_smul,RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro A
    apply conjOp_inj (r.matrix 1)
    have h := r.conj_mul 1 1 A
    rw [one_mul] at h
    exact h.symm
  map_mul' g h := LinearMap.ext fun A => r.conj_mul g h A

theorem adjoint_apply (g : L.G.Points) (A : EndE) (v : E) :
    r.adjointRep g A v = r.matrix g (A ((r.matrix g).symm v)) := rfl

private theorem conjOp_inverse (R : E ≃ₗ[ℂ] E) (A : EndE) :
    conjOp R A = R.toLinearMap.toContinuousLinearMap * A *
      Ring.inverse R.toLinearMap.toContinuousLinearMap := by
  exact congrArg (fun T : EndE => R.toLinearMap.toContinuousLinearMap * A * T)
    (Ring.inverse_unit R.toContinuousLinearEquiv.toUnit).symm

theorem holomorphic (d : ℕ) (p : (Fin d → ℂ) → L.G.Points)
    (hp : Differentiable ℂ (L.G.coord ∘ p)) (A : EndE) :
    Differentiable ℂ (fun z => r.adjointRep (p z) A) := by
  intro z
  obtain ⟨M,dM,hM⟩ := r.localLift d p hp z
  have hi : IsUnit (M z).toLinearMap.toContinuousLinearMap :=
    (M z).toContinuousLinearEquiv.toUnit.isUnit
  have dh := (dM.mul_const A).mul ((differentiableAt_inverse (𝕜 := ℂ) hi).comp z dM)
  apply dh.congr_of_eventuallyEq
  filter_upwards [hM] with t ht
  obtain ⟨a,_,ha⟩ := ht
  exact (conjOp_scalar ha A).symm.trans (conjOp_inverse _ _)

/-- Evaluation at w followed by reading the i-th coordinate. -/
def read (w : E) (i : I) : EndE →ₗ[ℂ] ℂ where
  toFun A := A w i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A product of entries of a lift and its inverse is a matrix coefficient
of the genuine adjoint representation on the rank-one operator v ⊗ eⱼ*. -/
theorem coefficient (v w : E) (i j : I) (g : L.G.Points) :
    read w i (r.adjointRep g ((ContinuousLinearMap.proj j).smulRight v)) =
      r.matrix g v i * (r.matrix g).symm w j := by
  change r.matrix g (((r.matrix g).symm w j) • v) i = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- The compact real form supplied by the metric gives global polynomial
coefficients for conjugation. -/
theorem regular_coeff (ℓ : EndE →ₗ[ℂ] ℂ) (A : EndE) :
    IsPoly L.G.coord (fun g => ℓ (r.adjointRep g A)) := by
  obtain ⟨ω,_,hk⟩ := L.hasMetric
  exact L.G.regular_coeff L.connected.isPreconnected (L.G.metricSubgroup L.Y L.action ω)
    hk r.adjointRep r.holomorphic ℓ A

theorem adjoint (v w : E) (i j : I) :
    IsPoly L.G.coord (fun g => r.matrix g v i * (r.matrix g).symm w j) := by
  simp_rw [← r.coefficient]
  exact r.regular_coeff _ _

private theorem nonzero_coord (v : E) (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

/-- Multiplication by a nonzero entry of the inverse gives a local
polynomial lift of the orbit of any projective point. -/
theorem regular (v : E) (hv : v ≠ 0) :
    LocalCoordinates L.G.coord (fun g => r.matrix g v) := by
  intro g
  obtain ⟨i,hi⟩ := nonzero_coord (r.matrix g v)
    (fun h => hv ((r.matrix g).injective (h.trans (map_zero _).symm)))
  obtain ⟨j,hj⟩ := nonzero_coord ((r.matrix g).symm v)
    (fun h => hv ((r.matrix g).symm.injective (h.trans (map_zero _).symm)))
  let p (t : L.G.Points) (k : I) := r.matrix t v k * (r.matrix t).symm v j
  refine ⟨fun t => p t i,p,r.adjoint v v i j,mul_ne_zero hi hj,
    fun k => r.adjoint v v k j,?_⟩
  intro t ht
  exact ⟨(r.matrix t).symm v j,right_ne_zero_of_mul ht,funext fun k => mul_comm _ _⟩

end PlotRepresentation

end NonlinearBKNMorphism.ProjectiveMonodromy
