import NonlinearBKNMorphism.Examples.ProjectiveAction

/-!
# The projectivization of a Hermitian subbundle in adapted frames

A smooth local representative in the ambient bundle restricts to
a smooth representative in the subbundle. A fixed complex-linear
retraction onto the subspace suffices, because the inclusion of lines
is imposed on an actual neighborhood. The curvature of the restricted
line follows by differentiation.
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


open Subbundles Filter
open scoped LinearAlgebra.Projectivization InnerProductSpace Topology

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T}
    {Ω : Subfibrations.TwoForm (B × V) X}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "X₀" => B × V
local notation "π₀" => P.f ∘ F.u
local notation "J₀" => F.fiberInclusion

/-- The ambient projective bundle in unitary frames centered at base
points. Each local representative is holomorphic in the fiber variables.
The final formula is the local dual tautological curvature on X. -/
structure AmbientLines (P : ComplexFiberBundleOver B V X S Y)
    (K : S → Gauge B E) (Ω : Subfibrations.TwoForm (B × V) X) where
  diff : ∀ s, DifferentiableAt ℝ (K s) 0
  unitary : ∀ s, unitaryAt (K s) 0
  point : S → X → ℙ ℂ E
  lift : S → X → X → E
  smooth : ∀ s x, P.f x = s → ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (lift s x) x
  reads : ∀ s x, P.f x = s → ∀ᶠ y in 𝓝 x, ∃ h : lift s x y ≠ 0,
    point s y = Projectivization.mk ℂ (lift s x y) h
  vertical : ∀ s x, P.f x = s → ∀ v : verticalSpace B V P.f x,
    D X₀ E (lift s x) x (P.J x v).val = Complex.I • D X₀ E (lift s x) x v.val
  curvature : ∀ s x, P.f x = s → ∀ u v,
    let V (w : X₀) := (D X₀ B P.f x w,D X₀ E (lift s x) x w)
    val Ω x ![u,v] = chernForm ((-1 : ℝ) • coefficient (K s))
      (0,lift s x x) (V u) (V v)

/-- The fiberwise bijection to lines in the subspace is purely set
theoretic. The standard inclusion of projective spaces describes the
map to the ambient bundle in a neighborhood of each fiber. -/
structure SubbundleLines (F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T)
    (A : AmbientLines P K Ω) (j : S → G →ₗᵢ[ℂ] E) where
  dim : Module.finrank ℂ G = k+1
  point : S → T → ℙ ℂ G
  bijective : ∀ s, Function.Bijective (point s ∘ F.fiberInclusion s)
  inclusion : ∀ s x, (P.f ∘ F.u) x = s → ∀ᶠ y in 𝓝 x,
    A.point s (F.u y) = Projectivization.map (j s).toLinearMap (j s).injective (point s y)

namespace SubbundleLines

variable {A : AmbientLines P K Ω} (C : SubbundleLines F A j)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
private theorem retract (J : G →ₗᵢ[ℂ] E) (r : E →ₗ[ℂ] G) (hr : ∀ w, r (J w) = w)
    (w : E) (hw : w ≠ 0) (p : ℙ ℂ G)
    (he : Projectivization.mk ℂ w hw = Projectivization.map J.toLinearMap J.injective p) :
    J (r w) = w ∧ ∃ h : r w ≠ 0, p = Projectivization.mk ℂ (r w) h := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [projective_inclusion J] at he
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
    have h : r w = a • v := by rw [← ha,map_smul,hr]
    have hl : J (r w) = w := by rw [h,map_smul,ha]
    refine ⟨hl,fun hz => hw (hl.symm.trans (by rw [hz,map_zero])),?_⟩
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a,h.symm⟩).symm

omit [FiniteDimensional ℂ G] [IsManifold 𝓘(ℂ,B × Affine.Model k) 1 T] in
include C in
/-- A local homogeneous section for the restricted line, including
the equality of the two differential lifts. -/
theorem representative (s : S) (x : T) (hx : (π₀) x = s) :
    ∃ r : T → G, ContMDiffAt 𝓘(ℝ,D₀) 𝓘(ℝ,G) ∞ r x ∧
      (∀ᶠ y in 𝓝 x, ∃ h : r y ≠ 0, C.point s y = Projectivization.mk ℂ (r y) h) ∧
      j s (r x) = A.lift s (F.u x) (F.u x) ∧
      ∀ v, j s (D D₀ G r x v) = D X₀ E (A.lift s (F.u x)) (F.u x) (F.du x v) := by
  let l := A.lift s (F.u x)
  have hl := A.smooth s (F.u x) hx
  obtain ⟨p,hp⟩ := (j s).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (j s).injective)
  let R := p.toContinuousLinearMap.restrictScalars ℝ
  let J := (j s).toContinuousLinearMap.restrictScalars ℝ
  let r := R ∘ l ∘ F.u
  have hr : ContMDiffAt 𝓘(ℝ,D₀) 𝓘(ℝ,G) ∞ r x :=
    R.contDiff.contMDiff.contMDiffAt.comp x (hl.comp x (F.smooth x))
  have he : ∀ᶠ y in 𝓝 x, J (r y) = l (F.u y) ∧ ∃ h : r y ≠ 0,
      C.point s y = Projectivization.mk ℂ (r y) h := by
    filter_upwards [C.inclusion s x hx, (F.smooth x).continuousAt.eventually
      (A.reads s (F.u x) hx)] with y hy hz
    obtain ⟨hn,he⟩ := hz
    exact retract (j s) p (fun w => LinearMap.congr_fun hp w)
      _ hn _ (he.symm.trans hy)
  refine ⟨r,hr,he.mono (fun _ h => h.2),he.self_of_nhds.1,?_⟩
  have h : J ∘ r =ᶠ[𝓝 x] l ∘ F.u := he.mono (fun _ h => h.1)
  have d := h.mfderiv_eq (I := 𝓘(ℝ,D₀)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp x J.differentiableAt.mdifferentiableAt (hr.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,J.fderiv,mfderiv_comp x (hl.mdifferentiableAt (by simp))
      ((F.smooth x).mdifferentiableAt (by simp))] at d
  exact fun v => DFunLike.congr_fun d v

omit [IsManifold 𝓘(ℂ,B × Affine.Model k) 1 T] in
/-- The induced homogeneous data on the actual projectivized subbundle. -/
theorem local_lift (s : S) (x : T) (hx : (π₀) x = s) :
    ∃ r : T → G, ContMDiffAt 𝓘(ℝ,D₀) 𝓘(ℝ,G) ∞ r x ∧
      (∀ᶠ y in 𝓝 x, ∃ h : r y ≠ 0, C.point s y = Projectivization.mk ℂ (r y) h) ∧
      (∀ v, F.π x v = 0 → D D₀ G r x (Complex.I • v) = Complex.I • D D₀ G r x v) ∧
      ∀ u v, F.pullForm Ω x u v = chernForm ((-1 : ℝ) • coefficient (induced (K s) (j s)))
        (0,r x) (F.π x u,D D₀ G r x u) (F.π x v,D D₀ G r x v) := by
  obtain ⟨r,hr,he,hx',hd⟩ := C.representative s x hx
  refine ⟨r,hr,he,?_,?_⟩
  · intro v hv
    let w : verticalSpace B V P.f (F.u x) := ⟨F.du x v,(F.project x v).trans hv⟩
    have hj : F.du x (Complex.I • v) = (P.J (F.u x) w).val :=
      (F.hol x v hv).trans ((inducedJ P R).vertical _ w)
    apply (j s).injective
    rw [hd,map_smul (j s),hd,hj]
    exact A.vertical s _ hx w
  intro u v
  rw [F.pullForm_apply,← inclusion_pullback (K s) (j s) (A.diff s) he.self_of_nhds.choose,
    hx']
  change val Ω (F.u x) ![F.du x u,F.du x v] = _
  refine (A.curvature s _ hx (F.du x u) (F.du x v)).trans ?_
  have hv (v) : D X₀ B P.f (F.u x) (F.du x v) = F.π x v := F.project x v
  exact congrArg₂ _ (Prod.ext (hv u) (hd u).symm) (Prod.ext (hv v) (hd v).symm)

end SubbundleLines
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
