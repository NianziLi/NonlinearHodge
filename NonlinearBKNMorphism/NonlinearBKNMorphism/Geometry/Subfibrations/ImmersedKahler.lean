import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedMeasure
import NonlinearBKNMorphism.Geometry.Subfibrations.HermitianRiemannian
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Positive adiabatic forms for pseudo-holomorphic families

Lemma 5.4 for an immersed family in a complex fiber bundle. The
positivity test only involves the given restriction of the inducing
form to the vertical tangent bundle. Continuity of the two quadratic
forms follows from smoothness of the pullbacks on the source.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

variable {Ω : Subfibrations.TwoForm (B × V) X}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    (F : ImmersedFamily I D T)
    (res : ∀ (x : X) (v w : verticalSpace B V P.f x),
      bilinear (Global.val Ω x) v.val w.val = ((m x).form v w).im)


variable [CompactSpace T] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
    {η : Subfibrations.TwoForm B S}

include res in
theorem adiabatic
    (hu : ∀ x v, F.du x (Complex.I • v) = I.J (F.u x) (F.du x v))
    (hΩ : SmoothTwo Ω)
    (ht : ∀ x v w, Ω x ![I.J x v,I.J x w] = Ω x ![v,w])
    (hη : Subfibrations.Hermitian (complexJ B S) η) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ≥ r,
      Subfibrations.Hermitian (complexJ D T)
        (pullTwo D F.u Ω + t • pullTwo D (P.f ∘ F.u) η) ∧
      (ClosedTwo Ω → ClosedTwo η →
        ClosedTwo (pullTwo D F.u Ω + t • pullTwo D (P.f ∘ F.u) η)) := by
  have : FiniteDimensional ℝ D := FiniteDimensional.trans ℝ ℂ D
  have := complexAtlasSmooth D T
  have := realAtlasOfComplex D T
  let J := complexJ D T
  let a := pullTwo D F.u Ω
  let b := pullTwo D (P.f ∘ F.u) η
  have hp := P.smooth.comp F.smooth
  have ph : PseudoHolomorphic J (complexJ B S) (P.f ∘ F.u) := by
    intro x v
    exact (F.projection x _).symm.trans
      ((map_smul (F.π x) Complex.I (show D from v)).trans
        (congrArg (fun b : B => Complex.I • b) (F.projection x v)))
  have s : SmoothTwo a := SmoothTwo.pull F.smooth hΩ
  have q : SmoothTwo b := SmoothTwo.pull hp hη.1
  have ha : TypeEleven J a := by
    intro x v w
    rw [pullTwo_apply, pullTwo_apply]
    change Ω (F.u x) ![F.du x (Complex.I • (show D from v)),F.du x (Complex.I • (show D from w))] =
      Ω (F.u x) ![F.du x v,F.du x w]
    rw [hu,hu,ht]
  have hb : TypeEleven J b := TypeEleven.pull ph hη.2.1
  have ca : Continuous (diagonal J a) := continuous_diagonal_of_smooth s
  have cb : Continuous (diagonal J b) := continuous_diagonal_of_smooth q
  have vert (z : TangentBundle 𝓘(ℝ,D) T) :
      diagonal J b z = η ((P.f ∘ F.u) z.1) ![F.π z.1 z.2,Complex.I • F.π z.1 z.2] := by
    rw [diagonal_pull ph, Function.comp_apply]
    exact congrArg (fun a : B => η ((P.f ∘ F.u) z.1) ![a,Complex.I • a])
      (F.projection z.1 z.2).symm
  have pos (z : TangentBundle 𝓘(ℝ,D) T) (hn : F.π z.1 z.2 ≠ 0) :
      0 < diagonal J b z := by
    rw [vert]
    exact hη.2.2 ⟨_,F.π z.1 z.2⟩ hn
  have bn (z) : 0 ≤ diagonal J b z := by
    by_cases h : F.π z.1 z.2 = 0
    · rw [vert, h]
      apply le_of_eq
      symm
      exact (η _).map_coord_zero (0 : Fin 2) rfl
    exact (pos z h).le
  have ap (z : TangentBundle 𝓘(ℝ,D) T) (hz : z.2 ≠ 0) (he : diagonal J b z = 0) :
      0 < diagonal J a z :=
    F.pull_positive res z.1 z.2 (Classical.byContradiction fun hn => (pos z hn).ne' he) hz
  obtain ⟨r,hr,h⟩ := positiveOnBundle _ _ ca cb (diagonal_smul J a) (diagonal_smul J b) bn ap
  exact ⟨r,hr,fun t ht' => ⟨⟨SmoothTwo.addScaled s q t,ha.addScaled hb t,h t ht'⟩,
    fun cl₁ cl₂ => ClosedTwo.addScaled (ClosedTwo.pull F.smooth cl₁) (ClosedTwo.pull hp cl₂) s q t⟩⟩

/-- Closed inducing and base forms supply all closed-power conditions
used for degrees on the source. -/
theorem adiabatic_of_induces {H : RealConnection B V P.f} {g : FiberwiseKahlerMetric P}
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
    (hu : ∀ x v, F.du x (Complex.I • v) = I.J (F.u x) (F.du x v))
    (hΩ : SmoothTwo Ω)
    (ht : ∀ x v w, Ω x ![I.J x v,I.J x w] = Ω x ![v,w])
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (cl : ClosedTwo Ω) (cl' : ClosedTwo η) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ≥ r,
      let Z := pullTwo D F.u Ω + t • pullTwo D (P.f ∘ F.u) η
      Subfibrations.Hermitian (baseComplex D T) Z ∧ ClosedTwo Z ∧
        ∀ k, ClosedPowerOn Z k := by
  have restricts (x : X) (a b : verticalSpace B V P.f x) :
      bilinear (Global.val Ω x) a.val b.val = ((fiberHermitian P g x).form a b).im :=
    (ind.restricts x a b).trans (fiberHermitian_im P g x a b).symm
  obtain ⟨r,hr,h⟩ := F.adiabatic (m := fiberHermitian P g) restricts hu hΩ ht hη
  refine ⟨r,hr,fun t ht' => ?_⟩
  obtain ⟨herm,hcl⟩ := h t ht'
  exact ⟨herm,hcl cl cl',closedPowerOn_of_closed herm.1 (hcl cl cl')⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
