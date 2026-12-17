import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductLifts

/-! Compact shrinkings of paired line frames, with one common parameter
neighborhood for the whole finite atlas. -/
noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι κ : Type*} {X : ComplexManifold.{0}}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "Z" => Coord n

namespace UniformChart

theorem common (j : B → Y → X.carrier) (s u : B) (A : Set X.carrier)
    (ha : IsOpen A) (D : Set Y) (hc : IsCompact D)
    (hj : ∀ y, ContinuousAt (Function.uncurry j) (s,y))
    (hD : ∀ y ∈ D, j s y ∈ A) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ D, j (s+t • u) y ∈ A := by
  let Q := Function.uncurry j ⁻¹' A
  have hq : ({s} : Set B) ×ˢ D ⊆ interior Q := by
    rintro ⟨b,y⟩ ⟨h,hy⟩
    change b = s at h
    subst b
    exact mem_interior_iff_mem_nhds.mpr ((hj y).preimage_mem_nhds (ha.mem_nhds (hD y hy)))
  obtain ⟨U,V,ho,_,hs,hv,he⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hq
  have ht : ContinuousAt (fun t : ℝ => s+t • u) 0 := by fun_prop
  have h0 : s + (0:ℝ) • u ∈ U := by simpa using hs (mem_singleton s)
  filter_upwards [ht.eventually (ho.eventually_mem h0)] with t h
  exact fun y hy => interior_subset (s := Q) (he (show (s+t • u,y) ∈ U ×ˢ V from ⟨h,hv hy⟩))

variable [CompactSpace Y] [T2Space Y]

theorem finite_frames (H : TotalLineAtlas X κ) (L : LineAtlas n Y ι)
    (g : Y → X.carrier) (hg : Continuous g) :
    ∃ (d : ℕ) (V K : Fin d → Set Y) (a : Fin d → ι) (k : Fin d → κ),
      (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ V i) ∧
      (∀ y, ∃ i, y ∈ interior (K i)) ∧ (∀ i, V i ⊆ L.U (a i)) ∧
      (∀ i, ∀ y ∈ closure (V i), g y ∈ H.U (k i)) := by
  classical
  choose a ha using L.cover
  choose k hk using fun y => H.cover (g y)
  have h : ∀ y : Y, ∃ V K : Set Y, IsOpen V ∧ IsCompact K ∧ K ⊆ V ∧
      y ∈ interior K ∧ V ⊆ L.U (a y) ∧ closure V ⊆ g ⁻¹' H.U (k y) := by
    intro y
    obtain ⟨V,hV,hy,hc,_⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := y)) ((L.isOpen _).inter ((H.isOpen _).preimage hg))
      (singleton_subset_iff.mpr ⟨ha y,hk y⟩)
    obtain ⟨W,hw,hyw,hwV,hcw⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hV hy
    refine ⟨V,closure W,hV,hcw,hwV,?_,?_,?_⟩
    · exact interior_maximal subset_closure hw (hyw (mem_singleton y))
    · exact fun _ hz => (hc (subset_closure hz)).1
    · exact fun _ hz => (hc hz).2
  choose V K hV hK hsub hmem hL hH using h
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun y => interior (K y))
    (fun _ => isOpen_interior) (fun y _ => mem_iUnion.mpr ⟨y,hmem y⟩)
  let e := (Fintype.equivFin ↥J).symm
  let r := fun i => (e i).val
  refine ⟨_,V ∘ r,K ∘ r,a ∘ r,k ∘ r,fun i => hV _,fun i => hK _,fun i => hsub _,?_,
    fun i => hL _,fun i y hy => hH _ hy⟩
  intro y
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ (mem_univ y))
  obtain ⟨hj,hz⟩ := mem_iUnion.mp hz
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hj⟩
  exact ⟨i,by simpa only [Function.comp_apply,r,hi] using hz⟩

end UniformChart
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
