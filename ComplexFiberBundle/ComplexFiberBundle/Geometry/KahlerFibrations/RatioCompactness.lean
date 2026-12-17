import ComplexFiberBundle.Geometry.KahlerFibrations.RatioBound
import ComplexFiberBundle.Geometry.KahlerFibrations.FiniteMontel

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    {I : Type*} [Finite I] {V K : I → Set Y}
local notation "J" => 𝓘(ℂ,Coord n)
local notation "C" => 𝓘(ℂ,ℂ)

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]
    {i₀ : I} {y₀ : Y} {u : ℕ → I → Y → ℂ} {t : ℕ → ℝ} {M : ℝ}

/-- Difference quotients in local holomorphic line frames with bounded
transition errors have a common convergent subsequence. The only
normalization is a zero value in one marked frame on each connected component. -/
theorem ratio_compactness_components (hV : ∀ i, IsOpen (V i)) (hK : ∀ i, IsCompact (K i))
    (sub : ∀ i, K i ⊆ V i) (cov : ∀ y, ∃ i, y ∈ interior (K i))
    (ht : Tendsto t atTop (𝓝 0)) (pos : ∀ m, 0 < t m) (hM : 0 ≤ M)
    (hnorm : ∀ y, ∃ z ∈ connectedComponent y, ∃ i, z ∈ V i ∧ ∀ᶠ m in atTop, u m i z = 0)
    (h : ∀ᶠ m in atTop, (∀ i, ∀ y ∈ V i, MDifferentiableAt J C (u m i) y) ∧
      (∀ i j, ∀ y ∈ V i ∩ V j, ‖u m i y - u m j y‖ ≤ M * (1 + t m * ‖u m j y‖))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : I → Y → ℂ, ∀ i,
      TendstoUniformlyOn (fun m => u (φ m) i) (b i) atTop (K i) ∧
      ∀ y ∈ interior (K i), MDifferentiableAt J C (b i) y := by
  obtain ⟨R,hR⟩ := Ratio.bounded (n := n) (u := u) hK sub cov ht pos hM hnorm h
    (fun f r hf => finiteMontel (n := n) (f := f) (M := r) hV hK sub hf)
  apply finiteMontel (M := R) hV hK sub
  filter_upwards [h,hR] with m hm hr
  exact fun i y hy => ⟨hm.1 i y hy,hr i y hy⟩

/-- Difference quotients in local holomorphic line frames with bounded
transition errors have a common convergent subsequence. The only
normalization is a zero value in one marked frame. -/
theorem ratio_compactness [PreconnectedSpace Y] (hV : ∀ i, IsOpen (V i)) (hK : ∀ i, IsCompact (K i))
    (sub : ∀ i, K i ⊆ V i) (cov : ∀ y, ∃ i, y ∈ interior (K i)) (hy : y₀ ∈ V i₀)
    (ht : Tendsto t atTop (𝓝 0)) (pos : ∀ m, 0 < t m) (hM : 0 ≤ M)
    (h : ∀ᶠ m in atTop, (∀ i, ∀ y ∈ V i, MDifferentiableAt J C (u m i) y) ∧
      (∀ i j, ∀ y ∈ V i ∩ V j, ‖u m i y - u m j y‖ ≤ M * (1 + t m * ‖u m j y‖)) ∧
      u m i₀ y₀ = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : I → Y → ℂ, ∀ i,
      TendstoUniformlyOn (fun m => u (φ m) i) (b i) atTop (K i) ∧
      ∀ y ∈ interior (K i), MDifferentiableAt J C (b i) y := by
  apply ratio_compactness_components (t := t) (M := M) hV hK sub cov ht pos hM
  · intro y
    refine ⟨y₀,?_,i₀,hy,h.mono fun _ hm => hm.2.2⟩
    exact isPreconnected_univ.subset_connectedComponent (Set.mem_univ y) (Set.mem_univ y₀)
  · exact h.mono fun _ hm => ⟨hm.1,hm.2.1⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
