import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRestartGlobal
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatShortTimeEvolution
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSectionFlow
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedMetricAndVolume

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Analysis.HarmonicMaps
open HeatFlow HeatFlow.Parametrix HeatFlow.Parabolic CompactRealFormMetricDescent
open LiftedSource Hadamard.GeodesicallyComplete
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
universe u

section
variable {B : ComplexManifold.{u}} {X : Type u} [TopologicalSpace X] {p : X → B.carrier}
  [InnerProductSpace ℝ B.model] [IsScalarTower ℝ ℂ B.model]
  {Γ : Type*} [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
local instance euclideanCoverDim : FiniteDimensional ℝ B.model :=
  FiniteDimensional.trans ℝ ℂ B.model

/-- A deck transformation is the identity between the corresponding lifted charts. -/
theorem deckHeatIsometry (hp : IsCoveringMap p)
    (hi : ∀ (γ : Γ) x, p (γ • x) = p x) (w : B.carrier → Bil B.model) :
    letI : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
    letI := realManifold (S := B) hp
    ∀ γ : Γ, HeatIsometry (metric (S := B) p w) (fun x => γ • x) := by
  let : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,B.model) ∞ X := realManifold (S := B) hp
  intro γ
  have he (x : X) :
      (fun z => chartAt B.model (γ • x) (γ • (chartAt B.model x).symm z)) =ᶠ[𝓝 (chartAt B.model x x)]
        (id : B.model → B.model) := by
    filter_upwards [(chartAt B.model x).open_target.mem_nhds
      ((chartAt B.model x).map_source (mem_chart_source B.model x))] with z hz
    rw [LiftedSource.chart_eq (S := B) hp,hi,hi,← LiftedSource.chart_eq (S := B) hp,
      (chartAt B.model x).right_inv hz]
    rfl
  constructor
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨(continuous_const_smul γ).continuousAt,?_⟩
    have h : ContDiffAt ℝ ∞ (fun z => chartAt B.model (γ • x)
        (γ • (chartAt B.model x).symm z)) (chartAt B.model x x) :=
      contDiffAt_id.congr_of_eventuallyEq (he x)
    exact h.contDiffWithinAt
  · intro x v z
    have hd : chartDifferential B.model B.model (fun x : X => γ • x) x =
        ContinuousLinearMap.id ℝ B.model := by
      exact (he x).fderiv_eq.trans fderiv_id
    rw [hd]
    unfold LiftedSource.metric
    rw [hi]
    rfl

variable [CompactSpace B.carrier] [T2Space B.carrier]
  {Y F G : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [T2Space Y] [SimplyConnectedSpace Y] [Group G] [MulAction G Y]

/-- Global equivariant harmonic map heat flow, with no local or global
solvability assumption and no a priori bound on higher spatial derivatives. -/
theorem coveringHeatEvolution
    (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hi : ∀ (γ : Γ) x, p (γ • x) = p x)
    (ht : ∀ x y, p y = p x → ∃! γ : Γ, γ • x = y)
    {w : B.carrier → Bil B.model} (hw : IsKahler w)
    (ρ : Γ →* G) {m : Y → Bil F}
    (hm : IsSmoothRiemannianMetric F m)
    (C : Hadamard.GeodesicallyComplete m) (hn : Hadamard.NPC m)
    (hsm : ∀ b : G, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (fun y : Y => b • y))
    (hiso : ∀ (b : G) (y : Y) (v z : F),
      m (b • y) (chartDifferential F F (fun x : Y => b • x) y v)
        (chartDifferential F F (fun x : Y => b • x) y z) = m y v z) :
    letI : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
    letI := realManifold (S := B) hp
    let g := LiftedSource.metric (S := B) p w
    ∀ f : X → Y, ContMDiff 𝓘(ℝ,B.model) 𝓘(ℝ,F) ∞ f →
      (∀ (γ : Γ) x, f (γ • x) = ρ γ • f x) →
      ∃ (u : X × ℝ → Y) (e q : B.carrier × ℝ → ℝ),
        (∀ r : ℝ, 1 < r → MetricHeatFlow g m (fun z => u (z.1,z.2+r))
          (fun z => e (p z.1,z.2+r)) (fun z => q (p z.1,z.2+r))) ∧
        (∀ (γ : Γ) x t, 0 < t → u (γ • x,t) = ρ γ • u (x,t)) ∧
        (∀ z, 0 ≤ e z) ∧ (∀ z, 0 ≤ q z) ∧
        MetricHeatFlowOn g m u (fun z => e (p z.1,z.2)) (fun z => q (p z.1,z.2)) (Ioi 0) ∧
        ContinuousOn u (univ ×ˢ Ici 0) ∧ ∀ x, u (x,0) = f x := by
  let : ChartedSpace B.model X := liftedChartedSpace (S := B) hp.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,B.model) ∞ X := realManifold (S := B) hp
  let : IsManifold 𝓘(ℝ,B.model) ∞ B.carrier := Submersion.underlyingRealManifold
  let : MeasurableSpace B.model := borel B.model
  let : BorelSpace B.model := ⟨rfl⟩
  intro g f hf he
  let L : Γ → Y → Y := fun γ y => ρ γ • y
  have H : HeatDeck (E := B.model) p f m L :=
    ⟨hp.isLocalHomeomorph,hi,ht,hf,fun γ => ⟨hsm _,hiso _⟩,
      fun y => by simp [L],fun a b y => by simp [L,mul_smul],he⟩
  have hg : IsSmoothRiemannianMetric B.model g := metric_smooth (S := B) hp hw
  have hd := deckHeatIsometry (B := B) hp hi w
  have hc := liftedSheetCharts (M := B) hp
  have inv : ∀ γ u v, Hadamard.GeodesicallyComplete.D m (L γ u,L γ v) =
      Hadamard.GeodesicallyComplete.D m (u,v) := by
    intro γ u v
    simp only [Hadamard.GeodesicallyComplete.D,L,distance_smul_eq hsm hiso]
  apply solve_of_local_evolutions (B := B) (L := L) (f := f) hp hs
    (fun x y h => (ht x y h.symm).exists) inv C hn hg
  · obtain ⟨t,ht',h₀,_⟩ := localEvolution_exists hc hs C hn H hg hm hd 0
    exact ⟨t,ht',h₀ t ht' le_rfl⟩
  · intro f₀ hf₀ he₀ M _
    have H₀ : HeatDeck (E := B.model) p f₀ m L :=
      ⟨H.proj,H.invariant,H.transitive,hf₀,H.action,H.unit,H.mul,he₀⟩
    obtain ⟨ε,hε,_,hr⟩ := localEvolution_exists hc hs C hn H₀ hg hm hd M
    exact ⟨ε,hε,fun u e q I s ho hs' hU hE => hr I u e q ho hU hE s hs'⟩

end
end ComplexFiberBundle.Analysis.HarmonicMaps
end
