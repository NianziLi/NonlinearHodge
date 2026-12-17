import ComplexFiberBundle.Geometry.Mabuchi.PoissonTestTransport

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {om : Forms n Y}

/-- Continuous representatives agreeing almost everywhere on an open
overlap agree at every point, by positivity of Kähler volume. -/
theorem scalar_overlap (ho : Kahler om) {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {u : Y → ℝ} {a b : Scalar n Y}
    (ha : u =ᵐ[(kahlerVolume om).restrict U] a.val)
    (hb : u =ᵐ[(kahlerVolume om).restrict V] b.val)
    {x : Y} (hx : x ∈ U) (hy : x ∈ V) : a.val x = b.val x := by
  by_contra h
  let W := U ∩ V ∩ {y | a.val y ≠ b.val y}
  have hw : IsOpen W := (hU.inter hV).inter (isClosed_eq a.property.1 b.property.1).isOpen_compl
  have hp := volume_pos ho hw.measurableSet (hw.mem_nhds (show x ∈ W from ⟨⟨hx,hy⟩,h⟩))
  rw [EventuallyEq,ae_restrict_iff' hU.measurableSet] at ha
  rw [EventuallyEq,ae_restrict_iff' hV.measurableSet] at hb
  have he : ∀ᵐ y ∂kahlerVolume om, y ∉ W := by
    filter_upwards [ha,hb] with y h₁ h₂
    exact fun hy => hy.2 ((h₁ hy.1.1).symm.trans (h₂ hy.1.2))
  exact hp.ne' (by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp he)

/-- Local smooth representatives give a single smooth scalar. A finite
subcover permits taking the exceptional sets simultaneously. -/
theorem scalar_of_local [CompactSpace Y] (ho : Kahler om) (u : Y → ℝ)
    (h : ∀ y, ∃ (U : Set Y) (v : Scalar n Y), IsOpen U ∧ y ∈ U ∧
      u =ᵐ[(kahlerVolume om).restrict U] v.val) :
    ∃ v : Scalar n Y, u =ᵐ[kahlerVolume om] v.val := by
  choose U v hoU hm he using h
  let f := fun y => (v y).val y
  have agree (x y : Y) (hy : y ∈ U x) : f y = (v x).val y :=
    scalar_overlap ho (hoU y) (hoU x) (he y) (he x) (hm y) hy
  have localEq (x : Y) : f =ᶠ[𝓝 x] (v x).val := by
    filter_upwards [(hoU x).mem_nhds (hm x)] with y hy
    exact agree x y hy
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (v x).property.1.continuousAt.congr_of_eventuallyEq (localEq x)
  have smooth : ∀ (c : Patch n Y) z, z ∈ c.dom → ContDiffAt ℝ ∞ (f ∘ c.param) z := by
    intro c z hz
    exact ((v (c.param z)).property.2 c z hz).congr_of_eventuallyEq
      ((localEq (c.param z)).comp_tendsto (c.hol z hz).continuousAt.tendsto)
  refine ⟨⟨f,hf,smooth⟩,?_⟩
  have cov : univ ⊆ ⋃ x, U x := fun y _ => mem_iUnion.mpr ⟨y,hm y⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hoU cov
  have hall : ∀ᵐ y ∂kahlerVolume om, ∀ x ∈ s, y ∈ U x → u y = (v x).val y :=
    (eventually_all_finset s).mpr fun x _ => (ae_restrict_iff' (hoU x).measurableSet).mp (he x)
  filter_upwards [hall] with y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hx',hy'⟩ := mem_iUnion.mp hx
  exact (hy x hx' hy').trans (agree x y hy').symm

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
