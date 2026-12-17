import ComplexFiberBundle.Geometry.KahlerFibrations.UniformFrameRatio
import ComplexFiberBundle.Geometry.KahlerFibrations.UniformFrameCover

/-! Fixed center and tangent direction for a smooth product. The line
transition functions are controlled before any choice of line lifts. -/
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

theorem smooth_real (H : TotalLineAtlas X κ) (k l : κ)
    (x : X.carrier) (hk : x ∈ H.U k) (hl : x ∈ H.U l) :
    ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,ℂ) ∞ (H.τ k l) x := by
  have h := H.hol k l x hk hl
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

end UniformChart
open UniformChart

variable [CompactSpace Y] [T2Space Y] {U : Set B}

theorem polarizedUniformFrames (H : TotalLineAtlas X κ) (L : LineAtlas n Y ι)
    (oU : IsOpen U) (j : B → Y → X.carrier)
    (hj : ∀ t ∈ U, ∀ y, ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞
      (Function.uncurry j) (t,y)) (s : B) (hs : s ∈ U) (u : B) :
    ∃ (d : ℕ) (V K : Fin d → Set Y) (a : Fin d → ι) (k : Fin d → κ) (M : ℝ),
      (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ V i) ∧
      (∀ y, ∃ i, y ∈ interior (K i)) ∧ (∀ i, V i ⊆ L.U (a i)) ∧
      (∀ i, ∀ y ∈ V i, j s y ∈ H.U (k i)) ∧ 0 ≤ M ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, s + t • u ∈ U ∧
        (∀ i, ∀ y ∈ V i, j (s + t • u) y ∈ H.U (k i)) ∧
        (∀ i l, ∀ y ∈ V i ∩ V l,
          ‖H.τ (k l) (k i) (j (s + t • u) y) / H.τ (k l) (k i) (j s y) - 1‖ ≤ M * t) := by
  have hjs : Continuous (j s) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hj s hs y).continuousAt.comp
      (show ContinuousAt (fun z : Y => (s,z)) y from continuousAt_const.prodMk continuousAt_id)
  obtain ⟨d,V,K,a,k,hV,hK,hKV,hcover,hL,hH⟩ := finite_frames H L (j s) hjs
  let F (i l : Fin d) := H.τ (k l) (k i) ∘ Function.uncurry j
  have hbd (i l : Fin d) : ∃ m : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ V i ∩ V l,
      ‖F i l (s+t • u,y) / F i l (s,y) - 1‖ ≤ m * |t| := by
    have hc : IsCompact (closure (V i) ∩ closure (V l)) :=
      (isClosed_closure.isCompact).inter_right isClosed_closure
    obtain ⟨m,hm⟩ := ratio_compact (F i l) s u _ hc
      (fun y hy => (smooth_real H (k l) (k i) _ (hH l y hy.2) (hH i y hy.1)).comp (s,y) (hj s hs y))
      (fun y hy => H.nonzero _ _ _ (hH l y hy.2) (hH i y hy.1))
    exact ⟨m,hm.mono fun _ ht y hy => ht y ⟨subset_closure hy.1,subset_closure hy.2⟩⟩
  choose m hm using hbd
  obtain ⟨C,hC⟩ := (finite_range (fun p : Fin d × Fin d => m p.1 p.2)).bddAbove
  have hM (i l : Fin d) : m i l ≤ max 0 C :=
    (hC (mem_range.mpr ⟨(i,l),rfl⟩)).trans (le_max_right _ _)
  refine ⟨d,V,K,a,k,max 0 C,hV,hK,hKV,hcover,hL,
    fun i y hy => hH i y (subset_closure hy),le_max_left _ _,?_⟩
  have hmove (i : Fin d) : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ V i, j (s+t • u) y ∈ H.U (k i) := by
    have h := common j s u _ (H.isOpen (k i)) (closure (V i))
      isClosed_closure.isCompact (fun y => (hj s hs y).continuousAt) (hH i)
    exact h.mono fun _ h y hy => h y (subset_closure hy)
  have hU : ∀ᶠ t : ℝ in 𝓝 0, s+t • u ∈ U := by
    have h : ContinuousAt (fun t : ℝ => s+t • u) 0 := by fun_prop
    exact h.eventually (oU.eventually_mem (by simpa using hs))
  have hM' := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hm i))
  have ha := (hU.and ((Filter.eventually_all.mpr hmove).and hM')).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [ha,self_mem_nhdsWithin] with t ht ht'
  refine ⟨ht.1,ht.2.1,fun i l y hy => ?_⟩
  have hp : 0 ≤ t := le_of_lt ht'
  have e := ht.2.2 i l y hy
  rw [abs_of_nonneg hp] at e
  exact e.trans (mul_le_mul_of_nonneg_right (hM i l) hp)
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
