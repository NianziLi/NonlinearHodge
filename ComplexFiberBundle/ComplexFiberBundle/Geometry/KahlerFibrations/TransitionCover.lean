import ComplexFiberBundle.Geometry.KahlerFibrations.TransitionBounds

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {g : ℕ → Bihol n Y} {r : ℕ → ℝ} {W : ↥(holFields (Coord n) Y)}
open FiberCalculus
local notation "Z" => Coord n

variable [CompactSpace Y] [T2Space Y]

/- Compact shrinkings in the fixed source and target atlas. -/
omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem lineFrameCover (L : LineAtlas n Y ι) :
    ∃ (d : ℕ) (V K : Fin d → Set Y) (a : Fin d → ι),
      (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ V i) ∧
      (∀ y, ∃ i, y ∈ interior (K i)) ∧ (∀ i, closure (V i) ⊆ L.U (a i)) := by
  classical
  choose a ha using L.cover
  have h : ∀ y : Y, ∃ V K : Set Y, IsOpen V ∧ IsCompact K ∧ K ⊆ V ∧
      y ∈ interior K ∧ closure V ⊆ L.U (a y) := by
    intro y
    obtain ⟨V,hV,hy,hc,_⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := y)) (L.isOpen _) (singleton_subset_iff.mpr (ha y))
    obtain ⟨K,hK,hK',hKV⟩ := exists_compact_subset hV (hy (mem_singleton y))
    exact ⟨V,K,hV,hK,hKV,hK',hc⟩
  choose V K hV hK hsub hmem hL using h
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun y => interior (K y))
    (fun _ => isOpen_interior) (fun y _ => mem_iUnion.mpr ⟨y,hmem y⟩)
  let e := (Fintype.equivFin ↥J).symm
  let z := fun i => (e i).val
  refine ⟨_,V ∘ z,K ∘ z,a ∘ z,fun i => hV _,fun i => hK _,fun i => hsub _,?_,fun i => hL _⟩
  intro y
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hJ (mem_univ y))
  obtain ⟨hj,hw⟩ := mem_iUnion.mp hw
  obtain ⟨i,hi⟩ := e.surjective ⟨w,hj⟩
  exact ⟨i,by simpa only [Function.comp_apply,z,hi] using hw⟩

/-- One bound on the logarithmic transition quotients of all overlapping
members of a finite cover. The automorphisms eventually stay in the same
line frames on every member. -/
theorem transitionCover (L : LineAtlas n Y ι) (hv : CompactVelocity g r W)
    (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m) :
    ∃ (d : ℕ) (V K : Fin d → Set Y) (a : Fin d → ι) (M : ℝ),
      (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ V i) ∧
      (∀ y, ∃ i, y ∈ interior (K i)) ∧ (∀ i, V i ⊆ L.U (a i)) ∧ 0 ≤ M ∧
      ∀ᶠ m in atTop, (∀ i, ∀ y ∈ V i, (g m).e y ∈ L.U (a i)) ∧
        ∀ i l, ∀ y ∈ V i ∩ V l,
          ‖L.τ (a l) (a i) ((g m).e y) / L.τ (a l) (a i) y - 1‖ ≤ M * r m := by
  obtain ⟨d,V,K,a,hV,hK,hKV,hcover,hL⟩ := lineFrameCover L
  have hbd (i l : Fin d) : ∃ C : ℝ, ∀ᶠ m in atTop, ∀ y ∈ V i ∩ V l,
      (g m).e y ∈ L.U (a i) ∧
      ‖L.τ (a l) (a i) ((g m).e y) / L.τ (a l) (a i) y - 1‖ ≤ C * r m := by
    have hc : IsCompact (closure (V i) ∩ closure (V l)) :=
      (isClosed_closure.isCompact).inter_right isClosed_closure
    have ho := (L.isOpen (a i)).inter (L.isOpen (a l))
    obtain ⟨C,hC⟩ := hv.compactRatio ht pos hc ho
      (fun _ hy => ⟨hL i hy.1,hL l hy.2⟩)
      (fun _ hy => transitionDifferentiable L (a l) (a i) hy.2 hy.1)
      (fun _ hy => L.nonzero _ _ _ hy.2 hy.1)
    refine ⟨C,?_⟩
    filter_upwards [hC] with m hm y hy
    have h := hm y ⟨subset_closure hy.1,subset_closure hy.2⟩
    exact ⟨h.1.1,h.2⟩
  choose C hC using hbd
  obtain ⟨D,hD⟩ := (finite_range (fun p : Fin d × Fin d => C p.1 p.2)).bddAbove
  have hM (i l : Fin d) : C i l ≤ max 0 D :=
    (hD (mem_range.mpr ⟨(i,l),rfl⟩)).trans (le_max_right _ _)
  refine ⟨d,V,K,a,max 0 D,hV,hK,hKV,hcover,fun i => subset_closure.trans
    (hL i),le_max_left _ _,?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hC i))]
    with m hm
  exact ⟨fun i y hy => (hm i i y ⟨hy,hy⟩).1,fun i l y hy =>
    (hm i l y hy).2.trans (mul_le_mul_of_nonneg_right (hM i l) (pos m).le)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
