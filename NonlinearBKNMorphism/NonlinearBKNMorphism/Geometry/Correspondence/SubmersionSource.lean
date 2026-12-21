import NonlinearBKNMorphism.Geometry.Correspondence.SmoothSourcePower
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots
import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

/-!
# The source volume and balanced coefficients for a submersion

Use the top exterior power of the Hermitian form as the source
measure. Normalize real coordinates on a product model by the product
of the two prescribed Haar measures. Closedness of the penultimate
power supplies the divergence equation, and the coordinate coefficients
are smooth even when the pointwise unitary frame is discontinuous.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Filter Coupling.Global
open scoped Manifold ContDiff Topology

section Smooth

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
    {Ω : Subfibrations.TwoForm E X} (hΩ : Subfibrations.Hermitian (baseComplex E X) Ω)
    {n : ℕ} {fr : X → Module.Basis (Fin n) ℂ E} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ E)

local instance sourceManifoldReal : IsManifold 𝓘(ℝ,E) ∞ X := Graphs.realBaseSmooth E X
local instance sourceFiniteReal : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

open private back_eq minusI_apply invertible
  from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

private theorem skew_smooth (p : X) (y : E) (hy : y ∈ (chartAt E p).target)
    (i j : Fin (2*n)) :
    ContDiffAt ℝ ∞ (fun z => (baseMetric Ω hΩ).skewMatrix b p z i j) y := by
  have hp := regularity_plot hΩ.1 (chartAt E p).open_target
    (p := (chartAt E p).symm) contMDiffOn_chart_symm
  have h := hp.1.contDiffAt ((chartAt E p).open_target.mem_nhds hy)
  have q := (ContinuousAlternatingMap.apply ℝ E ℝ ![b i,b j]).contDiff.contDiffAt.comp y h
  apply q.neg.congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
  have he := back_eq p _ ((chartAt E p).map_target hz)
  rw [(chartAt E p).right_inv hz] at he
  change (baseMetric Ω hΩ).skewMatrix b p z i j = -(plot Ω (chartAt E p).symm z ![b i,b j])
  rw [plot_eval]
  simp only [MetricTensor.skewMatrix, LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.comp_apply, LinearMap.comp_apply, minusI_apply, map_neg,
    LinearMap.neg_apply, baseMetric_form Ω hΩ, he]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]

/-- Smoothness of the density-weighted inverse in the atlas used for the
exterior power. -/
theorem powerBalance_smooth (hn : 0 < n) (hc : ClosedPowerIn b Ω fr)
    (i : Fin ((baseMetric Ω hΩ).atlas b n).count) (j l : Fin (2*n)) (y : E)
    (hy : y ∈ (((baseMetric Ω hΩ).atlas b n).patch i).chart.target) :
    ContDiffAt ℝ ∞ ((powerBalance hΩ hu b hn hc).D i j l) y := by
  let g := baseMetric Ω hΩ
  let p := (g.cover b n).index i
  exact KahlerMatrix.contDiffAt_weighted (A := g.skewMatrix b p)
    (skew_smooth hΩ b p y hy) (invertible g b (fr := fr) hu p y hy) _ j l

end Smooth

variable {B V X : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]

local instance productAtlasReal : IsManifold 𝓘(ℝ,B × V) ∞ X := Graphs.realBaseSmooth (B × V) X

/-- A balanced atlas and the corresponding volume in every smooth real
coordinate system, with the same product normalization in both statements. -/
theorem submersion_source {Ω : Subfibrations.TwoForm (B × V) X}
    (hΩ : Subfibrations.Hermitian (baseComplex (B × V) X) Ω)
    (hn : 0 < Module.finrank ℂ (B × V))
    (closed : ClosedPowerOn Ω (Module.finrank ℂ (B × V) - 1)) :
    let τ := (Module.finBasis ℝ B).addHaar
    let ν := (Module.finBasis ℝ V).addHaar
    let μ := wedgeVolume Ω hΩ
    ∃ (T : VolumeAtlas μ (τ.prod ν)) (g : Balanced T (Module.finrank ℂ (B × V))),
      T.Regular ∧ Graphs.Hamiltonian.FrameCharts g (unitaryFrame Ω hΩ) ∧
      (∀ i j l b, b ∈ (T.patch i).chart.target → ContDiffAt ℝ ∞ (g.D i j l) b) ∧
      ∀ c : OpenPartialHomeomorph X (B × V),
        ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source →
        ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target →
        Nonempty (DensityChart.InverseDensity μ (τ.prod ν) c) := by
  let d := Module.finrank ℂ (B × V)
  let p := (Module.finBasis ℝ B).prod (Module.finBasis ℝ V)
  let b : Module.Basis (Fin (2*d)) ℝ (B × V) := p.reindex (p.indexEquiv (realReference (B × V)))
  have hb : b.addHaar = (Module.finBasis ℝ B).addHaar.prod (Module.finBasis ℝ V).addHaar := by
    unfold b
    rw [Module.Basis.addHaar_reindex]
    exact Module.Basis.prod_addHaar _ _
  let G := baseMetric Ω hΩ
  have hm : wedgeVolume Ω hΩ = G.volume b d :=
    (wedgeVolume_eq_metric hΩ).trans (G.volume_basis _ _ b)
  have hu := unitaryFrame_spec Ω hΩ
  have hd := closedPower_of_plots hΩ hu b hn closed
  have hF := powerFrameCharts hΩ hu b hn hd
  dsimp only
  rw [hm,← hb]
  refine ⟨G.atlas b d,powerBalance hΩ hu b hn hd,⟨fun _ => contMDiffOn_chart,hF.smooth,hF.density⟩,
    hF,powerBalance_smooth hΩ hu b hn hd,?_⟩
  exact fun c cf ci => ⟨G.chartInverseDensity b d c cf ci⟩

end NonlinearBKNMorphism.Bochner
