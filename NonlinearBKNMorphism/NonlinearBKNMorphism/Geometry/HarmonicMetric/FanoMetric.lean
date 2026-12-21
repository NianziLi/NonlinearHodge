import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernHorizontal
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoEinstein

/-!
# The Fano criterion in terms of the action on the determinant

The original horizontal connection preserves the relative form. The
Hamiltonian is normalized on curvature vector fields by its scalar
action on the Hermitian determinant. These data imply both horizontal
identities for the normalized Chern form. No extension of the fiber
metric to a two-form on the total space is part of the hypotheses.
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

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℂ,B × E) 1 X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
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

local instance metricCriterionRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance metricCriterionRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance metricCriterionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (realizes : RealizesDbar P D)
    (l : ℝ) (hl : 0 < l) (ke : Einstein C hC g l)
    (hp : PreservesFiberForm g H)
    (hb : SmoothConjugateField P θbar)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)

local notation "O" => Centered.kahlerOperators g A D θ θbar

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (dΩ : Subfibrations.ClosedTwo Ω)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {R κ : X → Type*} [∀ x, AddCommGroup (R x)] [∀ x, Module ℂ (R x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (R x) (κ x))
    (par : ∀ x, LocalParallel c x)
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (moment : ∀ x v w, realPotential c x ![v,w] =
      l⁻¹ * ((4 * Real.pi)⁻¹ * curvatureAction C hC g A x v w))

local notation "K" => totalConnection P H θ θbar hb
local notation "dimB" => Module.finrank ℂ B

include hl ke hp hb ha hd dΩ par hf hg moment in
/-- Theorem 1.5 under the fiber Einstein and Hamiltonian hypotheses.
The degree, the harmonic metric on the linearization and the covariant
derivative formula all refer to the same relative tangent metric. -/
theorem fano_from_metric (hn : 0 < dimB)
    (hA : RelativeLift A) (hD : Lifting D) (flat : Graphs.FlatConnection (P := P) K)
    (higgs : (Graphs.realHiggs P θ).Integrable
      (Graphs.preferredCover (Graphs.dolbeaultJ P D) realizes))
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    ∀ u : SmoothSection B E P.f,
      (IsFlat u K ↔ IsHiggsSection P u D θ ∧ tangentDegree C hC realizes g Ω hΩ u = 0) ∧
      (IsFlat u K → ∃ (F : CenteredCover P u X) (h : F.Conditions O),
        let M := F.atlas h hA hD
        let R := F.realization h hA hD
        ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧ M.LinearHarmonic ∧
        (∀ s (v w : P.T10 (u.map s)),
          (inner ℂ (show E from R.pullbackEquiv s v) (show E from R.pullbackEquiv s w)).re =
            g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))) ∧
        ∀ i s, s ∈ (F.chart i).base.source →
          let t := (F.chart i).base s
          let Q := M.data i
          LinearHiggsAt (-lin ((F.chart i).horizontal O false)) (-Q.higgs) t ∧
          (∀ v w a, matrixCurvature (-lin Q.flatLift) v w t a = 0) ∧
          ∀ (v : B) (Z : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
            RealChart.pullback ((F.chart i).realCoefficient K)
              ((F.chart i).product.localGraph u) G (fun _ => v) Z t =
            fderiv ℝ Z t v + (Q.chern v t - Q.higgs v t -
              ContinuousLinearMap.adjoint (Q.higgs v t)) (Z t)) := by
  have orth := chern_orthogonal C hC realizes g H A ha hd hA hp
  have corr : Corrected c (normalized C hC realizes g l) 0 := by
    intro x v w
    change l⁻¹ * (detAtlas C hC realizes g).c₁ x ![H.lift x v,H.lift x w] +
      realPotential c x ![v,w] = 0
    rw [chern_horizontal C hC realizes g H A ha hd hA hp,moment]
    ring
  exact fano_from_einstein C hC realizes l hl ke orth hb ha hd hΩ dΩ c par hf hg corr
    hn hA hD flat higgs hU

end NonlinearBKNMorphism.HarmonicMetric
