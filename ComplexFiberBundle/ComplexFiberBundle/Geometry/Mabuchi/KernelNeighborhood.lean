import ComplexFiberBundle.Geometry.Mabuchi.LocalRealPotential
import ComplexFiberBundle.Geometry.Mabuchi.LocalPotentialExtension
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKVariationDual

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.BB
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

theorem open_patch_image (c : Patch n Y) {D : Set (Coord n)}
    (ho : IsOpen D) (hs : D ⊆ c.dom) : IsOpen (c.param '' D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hy : c.param z ∈ chartSet c := ⟨z,hs hz,rfl⟩
  have he : reader c (c.param z) = z :=
    (Classical.choose_spec (patchInverse c)).1 _ (hs hz)
  have h0 : reader c (c.param z) ∈ D := he.symm ▸ hz
  filter_upwards [c.openImage.mem_nhds hy,
    (readSpec c hy).2.2.continuousAt (ho.mem_nhds h0)] with y hy' hu
  exact ⟨reader c y,hu,(readSpec c hy').2.1⟩

theorem open_patch_ball (c : Patch n Y) {z : Coord n} (_hz : z ∈ c.dom)
    {r : ℝ} (_hr : 0 < r) (hsub : closedBall z r ⊆ c.dom) :
    IsOpen (c.param '' ball z r) :=
  open_patch_image c isOpen_ball (ball_subset_closedBall.trans hsub)

variable [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [BorelSpace Y]

/-- Realization of both local kernel weights by global smooth functions,
with equality of germs even at the boundary of the closed ball. -/
theorem local_kernel_neighborhood {Ω : Forms n Y} (hΩ : Kahler Ω) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) :
    ∃ (r : ℝ) (ψ ℓ : Y → ℝ), 0 < r ∧ closedBall z r ⊆ c.dom ∧
      SmoothPotential (n := n) ψ ∧ SmoothPotential (n := n) ℓ ∧
      (∀ x ∈ closedBall z r, ∀ᶠ y in 𝓝 x, curv (ψ ∘ c.param) y = Ω c y) ∧
      (∀ x ∈ closedBall z r, ℓ ∘ c.param =ᶠ[𝓝 x] logDens (Ω c)) := by
  obtain ⟨f,hf,he⟩ := local_real_potential hΩ c hz
  have hh : ∀ᶠ x in 𝓝 z, ∀ᶠ y in 𝓝 x, curv f y = Ω c y :=
    eventually_eventually_nhds.mpr he
  have hD : ∀ᶠ x in 𝓝 z, x ∈ c.dom := c.openDom.mem_nhds hz
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.and hh)
  have hsub : closedBall z r ⊆ c.dom := fun x hx => (hs hx).1
  obtain ⟨ψ,hψ,hψ'⟩ := extend_local_smooth c _ (isCompact_closedBall z r)
    c.openDom hsub (Subset.refl _) f (fun _ _ => hf.contDiffAt)
  obtain ⟨ℓ,hℓ,hℓ'⟩ := extend_local_smooth c _ (isCompact_closedBall z r)
    c.openDom hsub (Subset.refl _) (logDens (Ω c)) (fun _ h => density_log_smooth hΩ c h)
  refine ⟨r,ψ,ℓ,hr,hsub,hψ,hℓ,?_,hℓ'⟩
  intro x hx
  have hg : ∀ᶠ y in 𝓝 x, curv f y = Ω c y := (hs hx).2
  have hd : fderiv ℝ (fderiv ℝ (ψ ∘ c.param)) =ᶠ[𝓝 x] fderiv ℝ (fderiv ℝ f) :=
    ((hψ' x hx).fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  filter_upwards [hg,hd] with y hy h
  rw [← hy]
  unfold curv
  rw [h]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
