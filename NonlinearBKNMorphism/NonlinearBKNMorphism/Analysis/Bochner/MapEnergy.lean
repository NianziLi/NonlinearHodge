import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# Remark 3.2. The pointwise identity for maps

The full differential is the manifold derivative over ℝ. Its two components
are complex linear and conjugate linear into the holomorphic tangent model
of the target. We contract the actual pullback of the target form using a
unitary frame supplied by the source metric. This computation is pointwise,
so both Hermitian metrics may be non-Kähler.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.MapEnergy

open Coupling Subfibrations Graphs.Hamiltonian
open scoped Manifold ContDiff

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- Multiplication by i acting on real tangent vectors. -/
def rot (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] : V →ₗ[ℝ] V :=
  (Complex.I • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℝ

theorem square (w : V) : rot V (rot V w) = -w := by
  change Complex.I • Complex.I • w = -w
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem smul_split (c : ℂ) (w : V) :
    c • w = c.re • w + c.im • rot V w := by
  rw [← IsScalarTower.algebraMap_smul ℂ c.re, ← IsScalarTower.algebraMap_smul ℂ c.im]
  change _ = (c.re : ℂ) • w + (c.im : ℂ) • Complex.I • w
  rw [← mul_smul, ← add_smul, Complex.re_add_im]

private def split10 (A : B →L[ℝ] V) : B →ₗ[ℝ] V :=
  (2 : ℝ)⁻¹ • (A.toLinearMap - (rot V).comp (A.toLinearMap.comp (rot B)))

private def split01 (A : B →L[ℝ] V) : B →ₗ[ℝ] V :=
  (2 : ℝ)⁻¹ • (A.toLinearMap + (rot V).comp (A.toLinearMap.comp (rot B)))

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace N] [ChartedSpace V N]
  (φ : C^∞⟮𝓘(ℝ,B),M;𝓘(ℝ,V),N⟯)

/-- The complex-linear part of the differential at x. -/
def partialMap (x : M) : B →ₗ[ℂ] V where
  toFun := split10 (Global.D B V φ x)
  map_add' := map_add _
  map_smul' c v := by
    let A := Global.D B V φ x
    have h : split10 A (rot B v) = rot V (split10 A v) :=
      (parts_rotate (rot V) square A.toLinearMap v).1
    change split10 A (c • v) = c • split10 A v
    rw [smul_split c v, smul_split c (split10 A v), map_add, map_smul, map_smul, h]

/-- The conjugate-linear part of the differential at x. -/
def dbarMap (x : M) : B →ₗ⋆[ℂ] V where
  toFun := split01 (Global.D B V φ x)
  map_add' := map_add _
  map_smul' c v := by
    let A := Global.D B V φ x
    have h : split01 A (rot B v) = -rot V (split01 A v) :=
      (parts_rotate (rot V) square A.toLinearMap v).2
    change split01 A (c • v) = starRingEnd ℂ c • split01 A v
    rw [smul_split c v, smul_split _ (split01 A v), map_add, map_smul, map_smul, h]
    simp only [Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

theorem differential_split (x : M) (v : B) :
    partialMap φ x v + dbarMap φ x v = Global.D B V φ x v :=
  split_parts (rot V) (Global.D B V φ x) v

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℂ,B) 1 M] [IsManifold 𝓘(ℂ,V) 1 N]
  {Ω : Subfibrations.TwoForm B M} {η : Subfibrations.TwoForm V N}
  (hΩ : Subfibrations.Hermitian (baseComplex B M) Ω)
  (hη : Subfibrations.Hermitian (baseComplex V N) η)

local instance : IsManifold 𝓘(ℝ,V) ∞ N := Graphs.realBaseSmooth V N
local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

/-- Squared norm of a pure-type differential in the source and target metrics.
The sum uses one vector for each complex direction. -/
def squaredNorm {Ω : Subfibrations.TwoForm B M} {η : Subfibrations.TwoForm V N}
    (hΩ : Subfibrations.Hermitian (baseComplex B M) Ω)
    (hη : Subfibrations.Hermitian (baseComplex V N) η)
    (x : M) (y : N) (A : B → V) : ℝ :=
  ∑ i, (baseMetric η hη).form y (A (unitaryFrame Ω hΩ x i)) (A (unitaryFrame Ω hΩ x i))

/-- Contraction of any real two-form with the source metric. -/
def traceForm {Ω : Subfibrations.TwoForm B M}
    (hΩ : Subfibrations.Hermitian (baseComplex B M) Ω)
    (α : Subfibrations.TwoForm B M) (x : M) : ℝ :=
  contraction (unitaryFrame Ω hΩ x) (fun a b => Global.val α x ![a,b])

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
theorem alt (α : Coupling.TwoForm B) : (bilinear α).IsAlt := by
  intro v
  exact α.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)

theorem traceForm_unitary {fr : M → Module.Basis (Fin (Module.finrank ℂ B)) ℂ B}
    (hf : Unitary Ω fr) (α : Subfibrations.TwoForm B M) (x : M) :
    traceForm hΩ α x = contraction (fr x) (fun a b => Global.val α x ![a,b]) :=
  unitary_contraction hΩ (unitaryFrame_spec Ω hΩ) hf x _ (alt (Global.val α x))

/-- Remark 3.2 (`rmk:pointwise_map_identity`). No holomorphicity, compactness,
or closedness assumption is necessary for this identity. -/
theorem pointwise_map_identity (x : M) :
    squaredNorm hΩ hη x (φ x) (partialMap φ x) - squaredNorm hΩ hη x (φ x) (dbarMap φ x) =
      traceForm hΩ (pullTwo B φ η) x := by
  have eq : (fun a b => Global.val (pullTwo B φ η) x ![a,b]) =
      pull (bilinear (Global.val η (φ x))) (Global.D B V φ x) := by
    funext a b
    exact Global.val_pull φ η x a b
  rw [traceForm, eq]
  exact vertical_identity (rot V) (bilinear (Global.val η (φ x))) square
    (hη.2.1 (φ x)) (alt _) (unitaryFrame Ω hΩ x) (Global.D B V φ x)

end NonlinearBKNMorphism.Bochner.MapEnergy
