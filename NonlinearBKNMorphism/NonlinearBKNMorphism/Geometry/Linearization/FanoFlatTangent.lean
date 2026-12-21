import NonlinearBKNMorphism.Geometry.Linearization.FlatDerivativeLaws
import NonlinearBKNMorphism.Geometry.Correspondence.FanoHarmonic

/-!
The flat part of the section statement. The actual covariant derivative
lives on the smooth pullback vertical tangent bundle. It satisfies the
connection identities and its value is the local pullback computed
using any auxiliary connection. The curvature is zero in every frame.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance flatSectionRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance flatSectionRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance flatSectionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {K : RealConnection B E P.f} {u : SmoothSection B E P.f}

namespace Realization

variable {M : AdaptedAtlas S X B E} (R : Realization P u M)

/-- The same connection directly on the vertical spaces along u. -/
def verticalCovariant (σ : ∀ x, P.T10 (u.map x)) (s : S) (v : B) : P.T10 (u.map s) :=
  (R.pullbackEquiv s).symm (M.covariant (fun x => R.pullbackEquiv x (σ x)) s v)

omit [FiniteDimensional ℂ E] in
theorem verticalCovariant_read (hM : M.Smooth) (hm : M.LinearHarmonic)
    (σ : ∀ x, P.T10 (u.map x)) (s : S) (i : X) (hi : s ∈ (M.baseChart i).source)
    (hσ : M.SectionDiffAt (fun x => R.pullbackEquiv x (σ x)) s) (v : B) :
    R.frameEquiv hi (R.verticalCovariant σ s v) =
      M.frameCovariant (fun x => R.pullbackEquiv x (σ x)) i s v := by
  rw [← R.pullback_local hi, verticalCovariant, LinearEquiv.apply_symm_apply]
  exact M.covariant_read hM hm _ hi hσ v

end Realization

/-- Connection, curvature, identification of vertical fibers, and the
pullback computation with arbitrary auxiliary coefficients. -/
def FlatLinearization (u : SmoothSection B E P.f) (K : RealConnection B E P.f) : Prop :=
  ∃ (O : Centered.Operators P) (hA : RelativeLift O.A) (hD : Lifting O.D)
      (F : CenteredCover P u X) (h : F.Conditions O),
    let M := F.atlas h hA hD
    let R := F.realization h hA hD
    ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧ M.CovariantLaws ∧
    ∀ i s (hi : s ∈ (F.chart i).base.source),
      let t := (F.chart i).base s
      (∀ a : P.T10 (u.map s), (M.verticalBundle.localTriv i ⟨s,R.pullbackEquiv s a⟩).2 =
        R.frameEquiv (i := i) hi a) ∧
      (∀ v w a, matrixCurvature (M.flatMatrix i) v w t a = 0) ∧
      (∀ (v : B) (Z : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
        RealChart.pullback ((F.chart i).realCoefficient K) ((F.chart i).product.localGraph u)
          G (fun _ => v) Z t = fderiv ℝ Z t v + M.flatMatrix i v t (Z t)) ∧
      ∀ σ : ∀ x, P.T10 (u.map x),
        let W := fun x => R.pullbackEquiv x (σ x)
        M.SectionDiffAt W s → ∀ (v : B) (G : B × E → E →L[ℝ] E →L[ℝ] E),
          R.frameEquiv (i := i) hi (R.verticalCovariant σ s v) =
            RealChart.pullback ((F.chart i).realCoefficient K) ((F.chart i).product.localGraph u)
              G (fun _ => M.velocity i s v) (M.coefficients W i) t

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    {Ω : Subfibrations.TwoForm B S}
    {hΩ : Subfibrations.Hermitian (baseComplex B S) Ω}
    {C : Graphs.BaseCover (Graphs.dolbeaultJ P D)} {hC : C.toCover.Smooth}

/-- The single flat section conclusion has no degree or Higgs premise. -/
theorem FanoConclusion.flat_linearization (hc : FanoConclusion g A D θ θbar K C hC hΩ)
    (hf : IsFlat u K) : FlatLinearization (P := P) u K := by
  obtain ⟨hA,hD,F,h,hs,hm,_,hp⟩ := (hc u).2 hf
  let O := Centered.kahlerOperators g A D θ θbar
  let M := F.atlas h hA hD
  let R := F.realization h hA hD
  have hM := F.smooth h hA hD
  refine ⟨O,hA,hD,F,h,hs,M.covariant_laws hM hm (fun i => (F.chart i).invReal), ?_⟩
  intro i s hi
  have h₀ := (hp i s hi).2
  refine ⟨R.pullback_local (i := i) hi, ?_, h₀.2, ?_⟩
  · intro v w a
    exact (M.flatMatrix_curvature hm i ((F.chart i).base.map_source hi) v w a).trans (h₀.1 v w a)
  · intro σ W hσ v G
    exact (R.verticalCovariant_read hM hm σ s i hi hσ v).trans
      (h₀.2 (M.velocity i s v) (M.coefficients W i) G).symm

end NonlinearBKNMorphism.HarmonicMetric
