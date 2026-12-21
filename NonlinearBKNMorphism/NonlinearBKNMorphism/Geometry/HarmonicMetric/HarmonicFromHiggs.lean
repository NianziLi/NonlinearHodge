import NonlinearBKNMorphism.Geometry.HarmonicMetric.RegularHiggs
import NonlinearBKNMorphism.Geometry.HarmonicMetric.KillingFromMoment

/-!
# Intrinsic Higgs assumptions for harmonic linearization

The ambient complex atlas is not required to respect the projection
or the section. The pseudocurvature equations are tested on the original
total space. In the Fano degree criterion the comoment equation implies
the Killing condition, with relative holomorphicity of the conjugate
field tested by a bracket on the original vertical quotient.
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

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

section Harmonic

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B E P.f)
    (A : AlmostConnection P) (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

local notation "O" => Centered.kahlerOperators g A D θ θbar

local instance hModelComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private theorem signed_harmonic (F : CenteredCover P u X) (h : F.Conditions O)
    (hA : RelativeLift A) (hD : Lifting D)
    {K : RealConnection B E P.f} (hK : IsTotalConnection P A D θ θbar K)
    (flat : Graphs.FlatConnection (P := P) K)
    (hu : IsHiggsSection P u D θ) (hf : IsFlat u K)
    (hG : ∀ i s, s ∈ (F.chart i).base.source →
      HiggsAt ((F.chart i).horizontal O false) ((F.chart i).data O).T ((F.chart i).base s)) :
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
      ∀ (v : B) (W : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
        RealChart.pullback ((F.chart i).realCoefficient K)
          ((F.chart i).product.localGraph u) G (fun _ => v) W t =
        fderiv ℝ W t v + (Q.chern v t - Q.higgs v t -
          ContinuousLinearMap.adjoint (Q.higgs v t)) (W t) := by
  have hm := F.harmonic_of_flat h hA hD hK hu hf
    (fun i => (F.chart i).flat_curvature_germ K flat)
    hG
  refine ⟨hm.1,hm.2,F.pullback_metric h hA hD,?_⟩
  intro i s hs
  have hm' := F.adapted h hA hD i _ ((F.chart i).base.map_source hs)
  have hg := (F.chart i).linear_higgs O hs hu
    ((F.chart i).hreg O hs hA hD false) hm'.treg (hG i s hs)
  exact ⟨hg.negate,
    (F.chart i).flat_matrix O hs hK hf hm'.flatLift_regular
      ((F.chart i).flat_curvature_germ K flat s hs),
    (F.chart i).signed_pullback O hs hK hf hu hm'⟩

/-- Theorem 4.28 with the original integrable Higgs tensor. No adapted
coordinates or pseudocurvature equations in unitary frames are inputs. -/
theorem harmonic_from_integrable (u : SmoothSection B E P.f)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z]
    [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
    (T : Graphs.ComplexCoordinates.Cover (Graphs.dolbeaultJ P D).endomorphism Z)
    (hT : T.Smooth) (higgs : (Graphs.realHiggs P θ).Integrable T)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hp : PreservesFiberForm g H)
    (hb : SmoothConjugateField P θbar)
    (hk : ∀ C : Centered P u, C.Unitary g → ∀ t ∈ C.base.target, (C.data O).KillingAt t)
    {K : RealConnection B E P.f} (hK : IsTotalConnection P A D θ θbar K)
    (flat : Graphs.FlatConnection (P := P) K)
    (hu : IsHiggsSection P u D θ) (hf : IsFlat u K) :
    ∃ (F : CenteredCover P u X) (h : F.Conditions O),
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
        ∀ (v : B) (W : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
          RealChart.pullback ((F.chart i).realCoefficient K)
            ((F.chart i).product.localGraph u) G (fun _ => v) W t =
          fderiv ℝ W t v + (Q.chern v t - Q.higgs v t -
            ContinuousLinearMap.adjoint (Q.higgs v t)) (W t) := by
  obtain ⟨F,hF,hG⟩ := unitary_higgs O g T hT higgs u
  have h := F.conditions_of_preserves g H A D θ θbar hF ha hd hA hD hp hb
    (fun i => hk _ (hF i))
  exact ⟨F,h,signed_harmonic g A D θ θbar F h hA hD hK flat hu hf hG⟩

end Harmonic

local instance fanoAtRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance fanoAtRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance fanoAtComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ωX : Subfibrations.TwoForm (B × E) X}
    (ind : Induces g H (fun x => bilinear (val ωX x)))
    (smooth : Subfibrations.SmoothTwo ωX)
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
    (corr : Corrected c ωX 0)

local notation "K" => totalConnection P H θ θbar hb
local notation "dimB" => Module.finrank ℂ B
local notation "vol" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) dimB
local notation "W" => (fun x => bilinear (val ωX x))

include ind smooth hb ha hd dΩ par hf hg corr in
/-- Theorem 1.5 at the level of the given normalized Chern–Weil
representative and Hamiltonian presentation. The pullback metric, the adapted
coordinates and the Higgs and Killing equations in those coordinates
all come from the original geometric data. -/
theorem fano_from_integrable (hn : 0 < dimB) (l : ℝ) (hl : 0 < l)
    (closed : Subfibrations.ClosedTwo ωX)
    (hA : RelativeLift A) (hD : Lifting D) (flat : Graphs.FlatConnection (P := P) K)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z]
    [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
    (T : Graphs.ComplexCoordinates.Cover (Graphs.dolbeaultJ P D).endomorphism Z)
    (hT : T.Smooth) (higgs : (Graphs.realHiggs P θ).Integrable T)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    ∃ fr : S → Module.Basis (Fin dimB) ℂ B, Unitary Ω fr ∧
      ∀ u : SmoothSection B E P.f,
        (IsFlat u K ↔ IsHiggsSection P u D θ ∧
          degree vol fr (sectionForm u (fun x => l • W x)) = 0) ∧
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
  obtain ⟨fr,hfr,iff⟩ := kahler_degree_criterion ind smooth hb ha hd hΩ dΩ c par hf hg corr hn l hl
  refine ⟨fr,hfr,fun u => ⟨iff u,fun hu => ?_⟩⟩
  have hθ := ((iff u).mp hu).1
  obtain ⟨M,hM,hG,hr⟩ := unitary_higgs_regular O g T hT higgs u
  have h := M.conditions_of_closed ind smooth hb ha hd closed hA hD hM
    (fun i _ ht => (M.chart i).killing_of_moment A D c ind par smooth closed hb hU ht
      (hr i _ ht))
  have hK := totalConnection_spec P H A D θ θbar hb ha hd
  exact ⟨M,h,signed_harmonic g A D θ θbar M h hA hD hK flat hθ hu hG⟩

end NonlinearBKNMorphism.HarmonicMetric
