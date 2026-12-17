import ComplexFiberBundle.Geometry.PeriodMaps.PeriodCotangentTotalSpace
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodProjectedGerms

noncomputable section
open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


namespace HAtlas
variable {Y M J : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (A : HAtlas Y M J)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- Holomorphic at a point of a test domain, in the charts of the given atlas.
The source condition is local because partial equivalences have arbitrary
extensions off their sources. -/
def MapHolAt (x : T → Y) (t : T) : Prop :=
  ∀ i, x t ∈ (A.chart i).source →
    (∀ᶠ u in 𝓝 t, x u ∈ (A.chart i).source) ∧
      DifferentiableAt ℂ (fun u => A.chart i (x u)) t

theorem mapHolAt_of_chart {x : T → Y} {t : T} (i : J)
    (hs : ∀ᶠ u in 𝓝 t, x u ∈ (A.chart i).source)
    (hd : DifferentiableAt ℂ (fun u => A.chart i (x u)) t) : A.MapHolAt x t := by
  intro j hj
  have h₁ := (A.chart i).map_source hs.self_of_nhds
  have h₂ : (A.chart i).symm (A.chart i (x t)) ∈ (A.chart j).source := by
    rw [(A.chart i).left_inv hs.self_of_nhds]
    exact hj
  constructor
  · have hl := (A.overlap i j).eventually_mem
      (show A.chart i (x t) ∈ _ from ⟨h₁,h₂⟩)
    filter_upwards [hs,hd.continuousAt.eventually hl] with u hu hv
    have h : (A.chart i).symm (A.chart i (x u)) ∈ (A.chart j).source := hv.2
    rw [(A.chart i).left_inv hu] at h
    exact h
  · apply ((A.hol i j _ h₁ h₂).comp t hd).congr_of_eventuallyEq
    filter_upwards [hs] with u hu
    simp only [Function.comp_apply,(A.chart i).left_inv hu]

variable {A} in
theorem MapHolAt.continuousAt {x : T → Y} {t : T} (h : A.MapHolAt x t) :
    @ContinuousAt T Y _ A.topology x t := by
  let : TopologicalSpace Y := A.topology
  obtain ⟨i,hi⟩ := A.cover (x t)
  obtain ⟨hs,hd⟩ := h i hi
  have hc : ContinuousAt (A.chart i).symm (A.chart i (x t)) :=
    (A.op i).continuousAt_symm ((A.chart i).map_source hi)
  apply (hc.comp (f := fun u => A.chart i (x u)) hd.continuousAt).congr
  exact hs.mono fun _ hu => (A.chart i).left_inv hu

variable {A} in
theorem MapHolAt.comp {Z N K : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {B : HAtlas Z N K} {f : Y → Z} {x : T → Y} {t : T} (h : A.MapHolAt x t)
    (hf : A.Hol B f) : B.MapHolAt (f ∘ x) t := by
  obtain ⟨i,hi⟩ := A.cover (x t)
  obtain ⟨hs,hd⟩ := h i hi
  intro j hj
  have he : f ((A.chart i).symm (A.chart i (x t))) ∈ (B.chart j).source := by
    rw [(A.chart i).left_inv hi]
    exact hj
  obtain ⟨hl,hd'⟩ := hf i j _ ((A.chart i).map_source hi) he
  constructor
  · filter_upwards [hs,hd.continuousAt.eventually hl] with u hu hv
    rw [(A.chart i).left_inv hu] at hv
    exact hv
  · apply (hd'.comp t hd).congr_of_eventuallyEq
    filter_upwards [hs] with u hu
    simp only [Function.comp_apply,(A.chart i).left_inv hu]

end HAtlas

namespace Variation
variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] (g : T → S) (t : T)

theorem orbitHolAt_iff {y : T → OrbitSpace V.fiber} :
    V.OrbitHolAt y t ↔ V.torusAtlas.MapHolAt y t := by
  constructor
  · intro h i hi
    exact ⟨h.1.eventually_mem (i.e.open_source.mem_nhds hi),h.2 i.id i.e i.chart hi⟩
  · intro h
    refine ⟨?_,fun i e he hi => (h ⟨i,e,he⟩ hi).2⟩
    obtain ⟨i,hi⟩ := V.sheetCover (y t)
    obtain ⟨hs,hd⟩ := h i hi
    have hd' : DifferentiableAt ℂ (fun u => i.e (y u)) t := hd
    apply ((i.e.continuousAt_symm (i.e.map_source hi)).comp (f := fun u => i.e (y u)) hd'.continuousAt).congr
    exact hs.mono fun _ hu => i.e.left_inv hu

/-- A sheet with any prescribed underlying local frame containing the base point. -/
theorem sheetAtFrame (i : I) (y : OrbitSpace V.fiber)
    (hi : orbitBase V.fiber y ∈ (V.ch i).base.source) :
    ∃ e : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k),
      (V.ch i).IsPeriodChart e ∧ y ∈ e.source := by
  obtain ⟨b,rfl⟩ := orbit_onto V.fiber y
  obtain ⟨e,he,h,_⟩ := V.chart_at_lift i b (((V.ch i).source_iff b).mpr hi)
  exact ⟨e,he,h⟩

def fCoordinate (i : I) (p : LPoint (OrbitSpace V.fiber) (D k)) : D k :=
  (V.ch i).ff (orbitBase V.fiber p.base) p.val

theorem productHolAt_iff (i : I) {x : T → LPoint (OrbitSpace V.fiber) (D k)}
    (hi : orbitBase V.fiber (x t).base ∈ (V.ch i).base.source) :
    V.productAtlas.MapHolAt x t ↔ V.OrbitHolAt (LPoint.base ∘ x) t ∧
      DifferentiableAt ℂ (V.fCoordinate i ∘ x) t := by
  obtain ⟨e,he,hy⟩ := V.sheetAtFrame i _ hi
  let j : V.Sheet := ⟨i,e,he⟩
  rw [V.orbitHolAt_iff]
  constructor
  · intro h
    obtain ⟨hs,hd⟩ := h j hy
    exact ⟨V.torusAtlas.mapHolAt_of_chart j hs hd.fst,hd.snd⟩
  · rintro ⟨h,hd⟩
    obtain ⟨hs,hf⟩ := h j hy
    exact V.productAtlas.mapHolAt_of_chart j hs (hf.prodMk hd)

end Variation
end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
