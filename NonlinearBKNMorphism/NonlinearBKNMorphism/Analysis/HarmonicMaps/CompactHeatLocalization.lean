import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchOverlap
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameExtension

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open Parabolic CompactRealFormMetricDescent

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
  [ChartedSpace F Y] {π : D → S} {f : D → Y}


variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ D]
local notation "N" => Fin (Module.finrank ℝ E)

namespace HeatPatch

/-- Lower order term of the scalar Laplace-Beltrami operator, traced
in the same frame as the nondivergence symbol. -/
def drift (P : HeatPatch E F π f) (g : D → Bil E)
    (e : OrthonormalBasis N ℝ E) (A : E → E ≃L[ℝ] E) (x : E) : E :=
  -(∑ i, metricChristoffel (metricInChart g P.p) x (A x (e i)) (A x (e i)))

/-- Full-space coefficients with common first order bounds, agreeing
with the given metric on the closed ball of radius three r. -/
structure Coefficients (P : HeatPatch E F π f) (g : D → Bil E)
    (e : OrthonormalBasis N ℝ E) (A : E → E ≃L[ℝ] E) (b : E → E) (L : ℝ) : Prop where
  frame : BoundedFrame A L
  ortho : ∀ x ∈ closedBall P.center (3*P.r),
    SpatialFrame (metricInChart g P.p) x (fun i => A x (e i))
  trace : EqOn b (P.drift g e A) (closedBall P.center (3*P.r))
  smooth : ContDiff ℝ ∞ b
  bound : ∀ x, FirstBound b x L
  eventual : ∃ c T, ∀ x, T ≤ ‖x‖ → b x = c

omit [FiniteDimensional ℝ E] in
lemma Coefficients.enlarge {P : HeatPatch E F π f} {g : D → Bil E}
    {e : OrthonormalBasis N ℝ E} {A : E → E ≃L[ℝ] E} {b : E → E} {L L' : ℝ}
    (h : P.Coefficients g e A b L) (hl : L ≤ L') : P.Coefficients g e A b L' :=
  ⟨h.frame.enlarge hl,h.ortho,h.trace,h.smooth,
    fun x => ⟨(h.bound x).diff,(h.bound x).val.trans hl,(h.bound x).der.trans hl⟩,h.eventual⟩

theorem coefficientsExist (P : HeatPatch E F π f) {g : D → Bil E}
    (hg : IsSmoothRiemannianMetric E g) (e : OrthonormalBasis N ℝ E) :
    ∃ (A : E → E ≃L[ℝ] E) (b : E → E) (L : ℝ), P.Coefficients g e A b L := by
  let c := chartAt E P.p
  let G := metricInChart g P.p
  have smooth (x : E) (hx : x ∈ c.target) : ContDiffAt ℝ ∞ G x := by
    have h := metricInChart_smooth hg P.p (c.symm x) (c.map_target hx)
    rwa [show chartAt E P.p (c.symm x) = x from c.right_inv hx] at h
  have positive (x : E) (hx : x ∈ c.target) : ∀ v, v ≠ 0 → 0 < G x v v :=
    chart_positive hg.2.1 P.p hx
  have hr : 0 < 3*P.r := by linarith [P.hr]
  have hR : 3*P.r < 4*P.r := by linarith [P.hr]
  obtain ⟨A,⟨M,hA⟩,ho⟩ := extendMetricFrame e P.center hr hR c.open_target P.inside
    G smooth (fun _ _ _ _ => hg.1 _ _ _) positive
  have hs (x : E) (hx : x ∈ closedBall P.center (4*P.r)) :
      ContDiffAt ℝ ∞ (P.drift g e A) x := by
    have ht := P.inside hx
    have hinv : (G x).IsInvertible := by
      have h := metricInChart_isInvertible g hg.2.1 (c.map_target ht)
      rw [c.right_inv ht] at h
      exact h
    have hΓ := contDiffAt_metricChristoffel (smooth _ ht) hinv
    unfold drift
    apply ContDiffAt.neg
    apply ContDiffAt.sum
    intro i _
    have hd : ContDiffAt ℝ ∞ (fun z => A z (e i)) x :=
      hA.smooth.contDiffAt.clm_apply contDiffAt_const
    exact (hΓ.clm_apply hd).clm_apply hd
  obtain ⟨b,hb,he,hc,N',hN⟩ := extendCoefficient P.center hr hR hs
  refine ⟨A,b,max M N',hA.enlarge (le_max_left _ _),ho,he,hb,?_,_,_,hc⟩
  exact fun x => ⟨(hN x).diff,(hN x).val.trans (le_max_right _ _),
    (hN x).der.trans (le_max_right _ _)⟩

end HeatPatch

namespace HeatCover

/-- One constant controls all the inverse frames, determinant weights,
principal symbols, drifts and both smooth cutoffs, including derivatives. -/
structure FrameSystem (C : HeatCover E F π f) (g : D → Bil E) (e : OrthonormalBasis N ℝ E) where
  A : Fin C.count → E → E ≃L[ℝ] E
  b : Fin C.count → E → E
  L : ℝ
  one : 1 ≤ L
  coeff : ∀ i, (C.patch i).Coefficients g e (A i) (b i) L
  inner : ∀ i x, FirstBound (C.innerCut i) x L
  outer : ∀ i x, FirstBound (C.outerCut i) x L

omit [IsManifold 𝓘(ℝ,E) ∞ D] in
private theorem support_bound {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ M, ∀ L, M ≤ L → ∀ x, FirstBound u x L := by
  obtain ⟨R,hr⟩ := hc.isCompact.isBounded.subset_ball (0 : E)
  refine smoothConstantOutside hu (c := 0) (T := R) ?_
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro he
  have h := hr he
  rw [mem_ball,dist_zero_right] at h
  exact (not_lt.mpr hx) h

theorem frameSystemExists [IsManifold 𝓘(ℝ,E) ∞ S]
    (C : HeatCover E F π f) {g : D → Bil E} (hg : IsSmoothRiemannianMetric E g)
    (e : OrthonormalBasis N ℝ E) : Nonempty (C.FrameSystem g e) := by
  choose A b L h using fun i => (C.patch i).coefficientsExist hg e
  choose M hM using fun i => support_bound (C.cutoffs i).1 (C.cutoffs i).2.2.1
  choose T hT using fun i => support_bound (C.cutoffs i).2.1 (C.cutoffs i).2.2.2.1
  obtain ⟨B,hB⟩ := (finite_range (fun i => max (L i) (max (M i) (T i)))).bddAbove
  have hb (i) : max (L i) (max (M i) (T i)) ≤ max 1 B :=
    (hB ⟨i,rfl⟩).trans (le_max_right _ _)
  refine ⟨⟨A,b,max 1 B,le_max_left _ _,fun i =>
    (h i).enlarge (max_le_iff.mp (hb i)).1,?_,?_⟩⟩
  · exact fun i => hM i _ (max_le_iff.mp (max_le_iff.mp (hb i)).2).1
  · exact fun i => hT i _ (max_le_iff.mp (max_le_iff.mp (hb i)).2).2

end HeatCover

/-- Finite localization of the equivariant heat equation on a compact
base. It holds for an arbitrary continuous reference map; smoothness
is used later to write the nonlinear terms in the fiber coordinates. -/
theorem compactHeatLocalization [CompactSpace S] [T2Space S] [IsManifold 𝓘(ℝ,E) ∞ S]
    (hπ : SheetCharts E π) (hs : Function.Surjective π) (hf : Continuous f)
    {g : D → Bil E} (hg : IsSmoothRiemannianMetric E g) (e : OrthonormalBasis N ℝ E) :
    ∃ C : HeatCover E F π f, Nonempty (C.FrameSystem g e) := by
  obtain ⟨C⟩ := heatCoverExists (F := F) hπ hs hf
  exact ⟨C,C.frameSystemExists hg e⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
