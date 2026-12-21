import NonlinearBKNMorphism.Analysis.ChernLu.TensorGreen
import NonlinearBKNMorphism.Geometry.Correspondence.SemiKahlerSection

/-!
# Chern–Lu gap on a semi-Kähler manifold

Starting with the Hermitian form, use its own unitary frames, chart
atlas and top power measure. The primitive condition on the exterior
derivative supplies the divergence identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Frame

open Bochner Complex Filter MeasureTheory
open scoped Manifold Topology ContDiff

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local instance : IsManifold 𝓘(ℝ,E) ∞ M := Graphs.realBaseSmooth E M
local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

variable (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "dimC" => Module.finrank ℂ E
local notation "realBasis" => Module.finBasis ℝ E
local notation "metricAtlas" => MetricTensor.atlas (baseMetric Ω hΩ) (Module.finBasis ℝ E) (Module.finrank ℂ E)
local notation "frameΩ" => unitaryFrame Ω hΩ

variable {v : M → Fin (Module.finrank ℂ E) → V}
    {s : ∀ p, Frame (unitaryFrame Ω hΩ) v p (E × V)} (u : ∀ p, GraphGauge (s p))

include u in
/-- Corollary 3.15 with the measure of Ω^n. -/
theorem gap_semiKahler {κ : Type*} [Fintype κ] (hd : SemiKahler Ω hΩ)
    (a : TensorCharts s metricAtlas) (e : OrthonormalBasis κ ℂ V)
    {c : ℝ} (hc : 0 < c)
    (hbase : ∀ p, ∃ K, (s p).CotangentMatrix K ∧ LowerBound K c)
    (hcurv : ∀ p, (s p).GriffithsNonpositive) :
    ((∫ p, (s p).primeNorm ∂wedgeVolume Ω hΩ) +
      (c/2) * (∫ p, Schwarz.energy v p ∂wedgeVolume Ω hΩ) ≤
      ∫ p, (u p).gauge.defectNorm ∂wedgeVolume Ω hΩ) ∧
    ((∀ p j, DifferentiableAt ℂ ((u p).Γ j) (chartAt E p p, (u p).φ (chartAt E p p))) →
      ∀ p i, v p i = 0) := by
  have fc := (baseMetric Ω hΩ).frameChartsOfTrace realBasis (fr := frameΩ)
    (unitaryFrame_spec Ω hΩ) (semiKahler_trace Ω hΩ hd)
  have hchart : ∀ i, ∃ p : M, ((metricAtlas).patch i).chart = chartAt E p :=
    fun i => ⟨((baseMetric Ω hΩ).cover realBasis dimC).index i, rfl⟩
  have ha := AdaptedAtlas.of_frameCharts hchart fc
  rw [wedgeVolume_eq_metric hΩ]
  exact TensorCharts.gap_tensor fc.density u ha a e hc hbase hcurv

end NonlinearBKNMorphism.ChernLu.Frame
