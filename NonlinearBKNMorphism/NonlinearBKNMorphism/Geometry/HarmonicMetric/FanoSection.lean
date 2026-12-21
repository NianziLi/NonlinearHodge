import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionHarmonic
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicSection
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# The degree test and signed linearization over a Kähler base

The two-form on the total space is the normalized vertical Chern–Weil
representative, with vanishing basic correction. Its positive multiple
represents the unnormalized degree. All volume data and integration
potentials are obtained prior to choosing any section. The signed
linearization uses the same relative metric as the degree test.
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

local instance degreeRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance degreeRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance degreeComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ωX : Subfibrations.TwoForm (B × E) X}
    (ind : Induces g H (fun x => bilinear (val ωX x)))
    (smooth : Subfibrations.SmoothTwo ωX)
    (hb : SmoothConjugateField P θbar)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)

local notation "O" => Centered.kahlerOperators g A D θ θbar

include ind smooth ha hd hb in
/-- Closedness of the chosen representative supplies the mixed Cartan
identity, hence preservation of the metric in the harmonic atlas. -/
theorem CenteredCover.conditions_of_closed (F : CenteredCover P u ι)
    (closed : Subfibrations.ClosedTwo ωX)
    (hA : RelativeLift A) (hD : Lifting D) (hf : ∀ i, (F.chart i).Unitary g)
    (hk : ∀ i t, t ∈ (F.chart i).base.target → ((F.chart i).data O).KillingAt t) :
    F.Conditions O := by
  have hc : Graphs.MixedClosed (B × E) B P.f ωX := by
    intro p U ho h t ht a b c _ _
    rw [(regularity_plot smooth ho h).2 closed _ ht]
    rfl
  refine ⟨fun i => (hf i).data A D θ θbar,?_,hb,?_⟩
  · intro i
    exact (F.chart i).metric_of_mixed H g A D θ θbar ind ha hd hA hD smooth hc
  · intro i t ht v
    have h := hk i t ht
    have e := ((F.chart i).data O).real_decomposition t v
    exact ⟨_,_,e.1,e.2,(h v).1,(h _).1,(h v).2,(h _).2⟩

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
/-- With zero basic correction the degree of the unnormalized form tests
flatness on Higgs sections. No regularity of scalar integrands, unitary
frames, volume measure or choice of primitive is required. -/
theorem kahler_degree_criterion (hn : 0 < dimB) (l : ℝ) (hl : 0 < l) :
    ∃ fr : S → Module.Basis (Fin dimB) ℂ B, Unitary Ω fr ∧
      ∀ u : SmoothSection B E P.f, IsFlat u K ↔
        IsHiggsSection P u D θ ∧
          degree vol fr (sectionForm u (fun x => l • W x)) = 0 := by
  obtain ⟨fr,hfr⟩ := Bochner.exists_unitary Ω hΩ
  have hk := baseMetric_kahler Ω hΩ (Module.finBasis ℝ B) dΩ
  have fc := (baseMetric Ω hΩ).frameCharts (Module.finBasis ℝ B) (fr := fr) hfr hk
  have hz : Subfibrations.SmoothTwo (0 : Subfibrations.TwoForm B S) := by
    intro n p U _ _ t _
    have eq : Subfibrations.onPlot (0 : Subfibrations.TwoForm B S) p = 0 := by
      ext z v
      rfl
    rw [eq]
    exact contDiffWithinAt_const
  refine ⟨fr,hfr,fun u => ?_⟩
  have he := SectionPotentials.of_presentation u A D c ωX 0 ind smooth hz corr hf hg fc
    (intrinsicPotentials c hb fc (fun _ => contMDiffOn_chart) par ωX ind hf hg 0 corr)
      ha hd hn
  have ez : (fun s a b => val (0 : Subfibrations.TwoForm B S) s ![a,b]) = 0 := by
    funext s a b
    rfl
  have esc : sectionForm u (fun x => l • W x) = l • sectionForm u W := rfl
  rw [ez, sub_zero] at he
  rw [he,esc,degree_smul,mul_eq_zero]
  simp [hl.ne']

include ind smooth hb ha hd dΩ par hf hg corr in
/-- The normalized degree criterion and the signed correspondence on
the pullback vertical tangent in Theorem 1.5. The actual lift and the
flat lift of its linearization are both constructed. The flatness test
on the bundle uses brackets of its preferred coordinate lifts. -/
theorem fano_section_and_linearization (hn : 0 < dimB) (l : ℝ) (hl : 0 < l)
    (closed : Subfibrations.ClosedTwo ωX)
    (hA : RelativeLift A) (hD : Lifting D) (flat : Graphs.FlatConnection (P := P) K)
    (charts : ∀ x, ∃ C : Adapted (B := B) (V := E) P.f P.J, x ∈ C.total.source)
    (hk : ∀ (u : SmoothSection B E P.f) (C : Centered P u), C.Unitary g →
      ∀ t ∈ C.base.target, (C.data O).KillingAt t)
    (hG : ∀ (u : SmoothSection B E P.f) (C : Centered P u), C.Unitary g →
      ∀ s ∈ C.base.source, HiggsAt (C.horizontal O false) (C.data O).T (C.base s)) :
    ∃ fr : S → Module.Basis (Fin dimB) ℂ B, Unitary Ω fr ∧
      ∀ u : SmoothSection B E P.f,
        (IsFlat u K ↔ IsHiggsSection P u D θ ∧
          degree vol fr (sectionForm u (fun x => l • W x)) = 0) ∧
        (IsFlat u K → ∃ (F : CenteredCover P u S) (h : F.Conditions O),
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
  obtain ⟨F,hF⟩ := exists_unitary_cover u g (fun s => charts (u.map s))
  have h := F.conditions_of_closed ind smooth hb ha hd closed hA hD hF (fun i => hk u _ (hF i))
  have hK := totalConnection_spec P H A D θ θbar hb ha hd
  have hm := F.harmonic_of_flat h hA hD hK hθ hu
    (fun i => (F.chart i).flat_curvature_germ K flat)
    (fun i => hG u _ (hF i))
  refine ⟨F,h,hm.1,hm.2,F.pullback_metric h hA hD,?_⟩
  intro i s hs
  have hm' := F.adapted h hA hD i _ ((F.chart i).base.map_source hs)
  have hlin := (F.chart i).linear_higgs O hs hθ
    ((F.chart i).hreg O hs hA hD false) hm'.treg (hG u _ (hF i) s hs)
  exact ⟨hlin.negate,
    (F.chart i).flat_matrix O hs hK hu hm'.flatLift_regular
      ((F.chart i).flat_curvature_germ K flat s hs),
    (F.chart i).signed_pullback O hs hK hu hθ hm'⟩

end NonlinearBKNMorphism.HarmonicMetric
