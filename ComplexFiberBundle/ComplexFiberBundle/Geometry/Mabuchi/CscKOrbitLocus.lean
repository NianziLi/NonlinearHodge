import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseGeodesicOrbit

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart Orbit.FixedMetric IntegralTransport PotentialConnection
open Homogeneous GeodesicTrace InducedOrbit MeasureTheory
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]
    [ConnectedSpace Y] [T2Space Y] {Ω : Forms n Y}

def scalarIs (η : Forms n Y) (r : ℝ) : Prop :=
  ∀ (c : Patch n Y) z, z ∈ c.dom →
    ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (η c) z = r

/-- A constant is allowed to depend on the chosen metric. -/
def cscK (η : Forms n Y) : Prop := ∃ r : ℝ, scalarIs η r

/-- The whole cscK locus, in the ambient space of metrics represented by
smooth potentials. The definition does not use an orbit or a connected component. -/
def locus (Ω : Forms n Y) : Set (PotentialSpace Ω) := {η | cscK η.val}

variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {P : LieChart J E} {W : HolAction P n Y} {r : ℝ}

def LocusIdentification (W : HolAction P n Y) (Ω : Forms n Y) (r : ℝ) : Prop :=
  letI : TopologicalSpace (PotentialSpace Ω) := PotentialOrbit.potentialPatchTopology Ω
  IsClosed (locus Ω) ∧ IsConnected (locus Ω) ∧
  (∀ η ∈ locus Ω, scalarIs η.val r) ∧
  ∃ e : (J ⧸ W.stabilizer Ω) ≃ₜ ↥(locus Ω),
    (∀ q, (e q).val.val = formOrbit W Ω q) ∧
    IsClosedEmbedding (fun q => (e q).val) ∧
    Set.range (fun q => (e q).val) = locus Ω

omit [ConnectedSpace Y] in
/-- The ambient C-infinity topology and the quotient topology agree
on the full locus once transitivity has been established. -/
theorem identify_locus [ConnectedSpace J] {R : P.RealForm (W.stabilizer Ω)}
    (hg : GeodesicAndHarmonic W Ω R) (hc : ∀ q, scalarIs (formOrbit W Ω q) r)
    (ht : ∀ η, PotentialClass Ω η → cscK η → ∃ g, W.orbit Ω g = η) :
    LocusIdentification W Ω r := by
  let : TopologicalSpace (PotentialSpace Ω) := PotentialOrbit.potentialPatchTopology Ω
  let : ConnectedSpace (J ⧸ W.stabilizer Ω) :=
    Function.Surjective.connectedSpace (QuotientGroup.mk_surjective (s := W.stabilizer Ω))
      QuotientGroup.continuous_mk
  obtain ⟨j,hj,hcl⟩ := PotentialOrbit.potentialClosedEmbedding W hg
  have him : Set.range j = locus Ω := by
    ext η
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨r,(hj q).symm ▸ hc q⟩
    · intro h
      have hm : η.val ∈ Set.range (formOrbit W Ω) := by
        rw [hg.2.2.2.1]
        exact ht _ η.property h
      obtain ⟨q,hq⟩ := hm
      exact ⟨q,Subtype.ext ((hj q).trans hq)⟩
  refine ⟨him ▸ hcl.isClosed_range,?_,?_,?_⟩
  · rw [← him]
    exact isConnected_range hcl.continuous
  · intro η h
    rw [← him] at h
    obtain ⟨q,rfl⟩ := h
    rw [hj]
    exact hc q
  · let e := hcl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr him)
    exact ⟨e,hj,hcl,him⟩

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
