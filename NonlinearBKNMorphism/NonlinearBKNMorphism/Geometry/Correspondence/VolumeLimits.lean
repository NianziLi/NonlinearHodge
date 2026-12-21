import NonlinearBKNMorphism.Analysis.Vanishing.ScalarChartVolume

/-!
# Local L¹ convergence in charts and in Kähler volume

A single chart comparison constant controls all test functions on
the given compact set. In particular the local limit need only be
continuous on that set.
-/

noncomputable section

open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory Filter
open scoped Manifold ContDiff Topology

universe u

local instance volumeLimitReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance volumeLimitTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance volumeLimitManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance volumeLimitMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance volumeLimitBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance volumeLimitSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance volumeLimitBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local instance volumeLimitRealDim : FiniteDimensional ℝ Y.model :=
  Module.Finite.trans (R := ℝ) ℂ Y.model

local notation "τ" => Module.Basis.addHaar (realReference Y.model)

variable (x : Y.carrier) (K : Set Y.model) (hK : IsCompact K)
    (hk : K ⊆ (chartAt Y.model x).target)
local notation "e" => chartAt Y.model x

include hK hk

/-- A uniform coordinate bound for functions of global L¹ norm at most one. -/
theorem chart_norm_bound [CompactSpace Y.carrier] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Y.carrier → ℂ, Continuous f →
      (∫ y, ‖f y‖ ∂h.scalarVolume) ≤ 1 → (∫ z in K, ‖f ((e).symm z)‖ ∂τ) ≤ C := by
  let _ := h.scalarVolume_locallyFinite
  obtain ⟨C,hC,hcmp⟩ := h.chartIntegral_comparison x K hK hk
  refine ⟨C,hC,?_⟩
  intro f hf h₁
  have hi : Integrable (fun y => ‖f y‖) h.scalarVolume :=
    hf.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (hcmp _ hf.norm.continuousOn (fun _ _ => norm_nonneg _)).1.trans ?_
  have hle := setIntegral_le_integral (s := (e).symm '' K) hi
    (Eventually.of_forall fun _ => norm_nonneg _)
  simpa using mul_le_mul_of_nonneg_left (hle.trans h₁) hC.le

/-- Transfer convergence in reference coordinates to the corresponding compact
part of the manifold, with the actual Kähler volume. -/
theorem chart_tendsto {f : ℕ → Y.carrier → ℂ} {b : Y.model → ℂ} {l : Filter ℕ}
    (hf : ∀ n, Continuous (f n)) (hb : ContinuousOn b K)
    (ht : Tendsto (fun n => ∫ z in K, ‖f n ((e).symm z) - b z‖ ∂τ) l (𝓝 0)) :
    Tendsto (fun n => ∫ y in (e).symm '' K, ‖f n y - b ((e) y)‖ ∂h.scalarVolume) l (𝓝 0) := by
  obtain ⟨C,_,hcmp⟩ := h.chartIntegral_comparison x K hK hk
  have he : (e).symm '' K ⊆ (e).source :=
    Set.image_subset_iff.mpr fun _ hz => (e).map_target (hk hz)
  have hb' : ContinuousOn (fun y => b ((e) y)) ((e).symm '' K) := by
    refine hb.comp ((e).continuousOn.mono he) ?_
    rintro _ ⟨z,hz,rfl⟩
    rwa [(e).right_inv (hk hz)]
  have hlim : Tendsto (fun n => C * ∫ z in K, ‖f n ((e).symm z) - b z‖ ∂τ) l (𝓝 0) := by
    simpa using ht.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
  have hc : ContinuousOn (fun y => ‖f n y - b ((e) y)‖) ((e).symm '' K) :=
    ((hf n).continuousOn.sub hb').norm
  refine (hcmp _ hc (fun _ _ => norm_nonneg _)).2.trans_eq (congrArg (C * ·) ?_)
  exact setIntegral_congr_fun hK.measurableSet fun z hz => by rw [(e).right_inv (hk hz)]

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
