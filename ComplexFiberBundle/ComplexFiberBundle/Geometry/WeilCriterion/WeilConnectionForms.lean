import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Effective principal connection forms from an associated connection

The affine transformation law in bundle charts has a homogeneous group
action and the inhomogeneous Maurer–Cartan term. Complete reducibility of
the finite-dimensional representation splits the infinitesimal action.
Applying the resulting equivariant retraction in each chart preserves both
the affine transformation law and holomorphicity (Corollary 3.8).
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.Weil

open scoped Manifold

variable {R V W : Type*} [Ring R] [AddCommGroup V] [AddCommGroup W]
  [Module R V] [Module R W]

/-- An embedding in a semisimple module over the group algebra has an
equivariant linear retraction. -/
theorem exists_equivariant_retraction [IsSemisimpleModule R W]
    (τ : V →ₗ[R] W) (hτ : Function.Injective τ) :
    ∃ r : W →ₗ[R] V, Function.LeftInverse r τ := by
  obtain ⟨N, hN⟩ := exists_isCompl (LinearMap.range τ)
  let e := LinearEquiv.ofInjective τ hτ
  let r := e.symm.toLinearMap.comp ((LinearMap.range τ).projectionOnto N hN)
  refine ⟨r, fun v => ?_⟩
  change e.symm ((LinearMap.range τ).projectionOnto N hN (e v)) = v
  rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]

section Coordinates

variable {G ι S B P Q : Type*} [Group G] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [Module (MonoidAlgebra ℂ G) P] [Module (MonoidAlgebra ℂ G) Q]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G) Q]

/-- Holomorphic forms in bundle charts with the affine connection change
of coordinates. `baseChange` acts on tangent components and `shift` is the
inhomogeneous term evaluated in the receiving chart. -/
structure ConnectionForms (U : ι → TopologicalSpace.Opens S)
    (transition : ι → ι → S → G) (baseChange : ι → ι → S → B →L[ℂ] B)
    (shift : ι → ι → S → B → P) where
  coeff : ι → S → B →L[ℂ] P
  hol : ∀ i, MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ, B →L[ℂ] P) (coeff i) (U i)
  overlap : ∀ i j s, s ∈ U i → s ∈ U j → ∀ v,
    coeff j s (baseChange i j s v) =
      MonoidAlgebra.of ℂ G (transition i j s) • coeff i s v + shift i j s v

variable {U : ι → TopologicalSpace.Opens S} {transition : ι → ι → S → G}
  {baseChange : ι → ι → S → B →L[ℂ] B} {shift : ι → ι → S → B → P}

/-- Equivariant coefficient maps push connection forms forward in every
chart, preserving the prescribed shift and complex differentiability. -/
def ConnectionForms.map [FiniteDimensional ℂ P] (a : ConnectionForms U transition baseChange shift)
    (τ : P →ₗ[MonoidAlgebra ℂ G] Q) :
    ConnectionForms U transition baseChange (fun i j s v => τ (shift i j s v)) := by
  let T : P →L[ℂ] Q := (τ.restrictScalars ℂ).toContinuousLinearMap
  refine ⟨fun i s => T.comp (a.coeff i s), ?_, ?_⟩
  · intro i s hs
    exact ((ContinuousLinearMap.compL ℂ B P Q T).differentiable).comp_mdifferentiableWithinAt
      (a.hol i s hs)
  · intro i j s hi hj v
    change τ (a.coeff j s (baseChange i j s v)) =
      MonoidAlgebra.of ℂ G (transition i j s) • τ (a.coeff i s v) + τ (shift i j s v)
    rw [a.overlap i j s hi hj v, map_add, map_smul]

/-- An associated connection obeying the induced affine transition law
gives a connection on the effective principal bundle in the same charts.
The action on the principal side is the effective adjoint representation. -/
theorem connectionForms_iff_of_semisimple [FiniteDimensional ℂ P] [FiniteDimensional ℂ Q]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) Q]
    (τ : P →ₗ[MonoidAlgebra ℂ G] Q) (hτ : Function.Injective τ) :
    Nonempty (ConnectionForms U transition baseChange shift) ↔
      Nonempty (ConnectionForms U transition baseChange (fun i j s v => τ (shift i j s v))) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.map τ⟩
  · rintro ⟨b⟩
    obtain ⟨r, hr⟩ := exists_equivariant_retraction τ hτ
    have e : (fun i j s v => r (τ (shift i j s v))) = shift :=
      funext fun i => funext fun j => funext fun s => funext fun v => hr _
    exact e ▸ (show Nonempty (ConnectionForms U transition baseChange
      (fun i j s v => r (τ (shift i j s v)))) from ⟨b.map r⟩)

end Coordinates
end NonlinearHodge.PaperGeometry.Weil
