import NonlinearBKNMorphism.Examples.ProjectiveHamiltonian
import NonlinearBKNMorphism.Examples.ProjectivePotential

/-!
# The split degree from projective unitary actions

In a unitary trivialization, the real parts of the conjugate pair act
on lines by skew-Hermitian operators. The homogeneous Rayleigh quotient
provides a single potential over the entire fiber, independently of
the choice of local representatives of its lines.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance projectiveActionSource : IsManifold 𝓘(ℝ,B × (Affine.Model k)) ∞ T := Graphs.realBaseSmooth (B × (Affine.Model k)) T
local instance projectiveActionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveActionBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × (Affine.Model k)) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)

open Subbundles Subbundles.Projective537 Affine
open scoped LinearAlgebra.Projectivization InnerProductSpace

open scoped Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : S → Gauge B E}

/-- The ambient projective action in local homogeneous coordinates.
Infinitesimal actions agree modulo the tautological line. -/
structure UnitaryAction (K : S → Gauge B E) (Ω : Subfibrations.TwoForm (B × V) X)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) where
  point : S → X → ℙ ℂ E
  L : S → B → E →L[ℂ] E
  skew : ∀ s b u v, ⟪L s b u,v⟫_ℂ + ⟪u,L s b v⟫_ℂ = 0
  charts : ∀ s x, P.f x = s → ∃ r : X → E,
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ r x ∧
    (∀ᶠ y in 𝓝 x, ∃ h : r y ≠ 0, point s y = Projectivization.mk ℂ (r y) h) ∧
    (∀ b, ∃ a : ℂ, D (B × V) E r x (realField θ θbar b x) =
      L s b (r x) - a • r x) ∧
    (∀ u v : verticalSpace B V P.f x, val Ω x ![u.val,v.val] =
      chernForm ((-1 : ℝ) • coefficient (K s)) (0,r x)
        (0,D (B × V) E r x u.val) (0,D (B × V) E r x v.val))

variable (C : UnitaryAction K Ω θ θbar)

include C in
/-- The projective potential solves the required Hamiltonian equation.
The gauges and generators at different base points may be chosen separately. -/
theorem UnitaryAction.hamiltonian (hd : ∀ s, DifferentiableAt ℝ (K s) 0) :
    FiberHamiltonian (I₀) (θ₀) (A₀) Ω := by
  intro s b
  let c := Complex.I • (b+b)
  let M := C.L s c
  let p := projectivePotential M ∘ C.point s
  refine ⟨p, fun x hx => ?_⟩
  obtain ⟨r,hr,hp,hL,hw⟩ := C.charts s x hx
  obtain ⟨hz,_⟩ := hp.self_of_nhds
  have he : p =ᶠ[𝓝 x] potential M ∘ r := by
    filter_upwards [hp] with y hy
    obtain ⟨hn,hy⟩ := hy
    exact (congrArg (projectivePotential M) hy).trans (projectivePotential_mk M hn)
  have hm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (potential M) (r x) :=
    contMDiffAt_iff_contDiffAt.mpr (potential_smooth M hz)
  refine ⟨(hm.comp x hr).congr_of_eventuallyEq he, fun v => ?_⟩
  have h := he.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp x (hm.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h v.val).trans ?_
  obtain ⟨a,ha⟩ := hL c
  rw [hw,rotated_shift,ha]
  exact potential_contraction M (K s) (hd s) (C.skew s c) hz
    (D (B × V) E r x v.val) a

section Endomorphism

variable [FiniteDimensional ℂ E]

local instance projectiveActionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

/-- In a unitary frame, the Higgs and conjugate velocities are the
projectivizations of a matrix and its adjoint. -/
structure EndomorphismAction (K : S → Gauge B E) (Ω : Subfibrations.TwoForm (B × V) X)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) where
  point : S → X → ℙ ℂ E
  matrix : S → B → E →L[ℂ] E
  charts : ∀ s x, P.f x = s → ∃ r : X → E,
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ r x ∧
    (∀ᶠ y in 𝓝 x, ∃ h : r y ≠ 0, point s y = Projectivization.mk ℂ (r y) h) ∧
    (∀ b, ∃ a d : ℂ, D (B × V) E r x (realVertical P x (θ.field x b)).val =
      matrix s b (r x) - a • r x ∧
      D (B × V) E r x (realVertical P x (θbar x (baseBar b))).val =
        (matrix s b).adjoint (r x) - d • r x) ∧
    (∀ u v : verticalSpace B V P.f x, val Ω x ![u.val,v.val] =
      chernForm ((-1 : ℝ) • coefficient (K s)) (0,r x)
        (0,D (B × V) E r x u.val) (0,D (B × V) E r x v.val))

def EndomorphismAction.unitary (U : EndomorphismAction K Ω θ θbar) :
    UnitaryAction K Ω θ θbar where
  point := U.point
  L s b := (2 : ℝ)⁻¹ • (U.matrix s b - (U.matrix s b).adjoint)
  skew s b u v := by
    simp only [smul_apply, sub_apply]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right,Complex.conj_ofReal]
    ring
  charts s x hx := by
    obtain ⟨r,hr,hp,hM,hw⟩ := U.charts s x hx
    refine ⟨r,hr,hp,fun b => ?_,hw⟩
    obtain ⟨a,d,ha,hd⟩ := hM b
    let v := intrinsic θ θbar x b
    have hv : v + v = θ.field x b - θbar x (baseBar b) := by
      unfold v intrinsic
      module
    have he : realField θ θbar b x + realField θ θbar b x =
        (realVertical P x (θ.field x b)).val - (realVertical P x (θbar x (baseBar b))).val := by
      change vr v.val + vr v.val = _
      rw [← vr_add,← Submodule.coe_add,hv]
      rfl
    let d' := D (B × V) E r x
    have h := (map_add d' (realField θ θbar b x) (realField θ θbar b x)).symm.trans
      ((congrArg d' he).trans (map_sub d' _ _))
    unfold d' at h
    rw [ha,hd,← two_smul ℝ] at h
    refine ⟨(2 : ℝ)⁻¹ • (a-d),?_⟩
    refine (inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)
      (d' (realField θ θbar b x))).symm.trans ((congrArg ((2 : ℝ)⁻¹ • ·) h).trans ?_)
    rw [smul_apply,sub_apply,smul_assoc,sub_smul,← smul_sub]
    abel_nf

end Endomorphism

variable [MeasurableSpace T] [FiniteDimensional ℂ E]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [MeasurableSpace (ℙ ℂ G)]
    {j : S → G →ₗᵢ[ℂ] E} {q : ∀ s, F.Fiber s ≃ᵐ ℙ ℂ G}

local notation "n₀" => Module.finrank ℂ B
local notation "A₁" s => induced (K s) (j s)

namespace AffineAtlas

variable [BorelSpace T] [SecondCountableTopology T] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace T] [T2Space T] (A : AffineAtlas K j q Ω)

include A C in
/-- Corollary 5.38 with the Hamiltonians computed from the projective
action in a unitary frame. -/
theorem split_adiabatic_of_unitary
    (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (A₁ s) 0) :=
  A.split_adiabatic_of_hamiltonians hs ind hΩ H hη
    (fun _ => C.hamiltonian hs A.diff) hn hl

include A in
/-- The matrix-adjoint model requires no Hamiltonian hypothesis. -/
theorem split_adiabatic_of_endomorphism (U : EndomorphismAction K Ω θ θbar)
    (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (A₁ s) 0) :=
  A.split_adiabatic_of_unitary hs ind hΩ H hη U.unitary hn hl

end AffineAtlas
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
