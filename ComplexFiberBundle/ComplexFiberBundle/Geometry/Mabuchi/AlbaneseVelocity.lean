import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseSubgroup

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
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]

local notation "Z" => Coord n

namespace AlbaneseMap
variable (a : AlbaneseMap n Y V T)

/-- Holomorphic fields tangent to the fibers of the Albanese map. -/
def vertical : Submodule ℂ (holFields Z Y) where
  carrier := {W | ∀ c z, z ∈ c.dom → a.d c z (patchField W c z) = 0}
  zero_mem' := by
    intro c z _
    have h : patchField (0 : holFields Z Y) c z = 0 := by
      unfold patchField
      exact map_zero _
    rw [h,map_zero]
  add_mem' := by
    intro W F hW hF c z hz
    rw [patch_add,map_add,hW c z hz,hF c z hz,zero_add]
  smul_mem' := by
    intro b W h c z hz
    have e : patchField (b • W) c z = b • patchField W c z :=
      map_smul (fderiv ℂ (reader c ∘ (chartAt Z (c.param z)).symm)
        (chartAt Z (c.param z) (c.param z))) b (W.val (c.param z))
    rw [e,map_smul,h c z hz,smul_zero]

theorem mem_vertical (W : holFields Z Y) :
    W ∈ a.vertical ↔ KillsOneForms (patchField W) := a.d_iff _

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Any limiting holomorphic velocity of automorphisms fixing the
Albanese map has zero differential in every translation coordinate. -/
theorem vertical_of_velocity (g : ℕ → Bihol n Y) (r : ℕ → ℝ) (W : holFields Z Y)
    (hg : ∀ i, g i ∈ a.kernel) (hv : CompactVelocity g r W)
    (ht : Tendsto r atTop (𝓝 0)) (hr : ∀ i, 0 < r i) : W ∈ a.vertical := by
  intro c z hz
  by_contra hn
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hn)
  let y := c.param z
  let f := ℓ ∘ a.coord (a.val y) ∘ a.val
  have hder : HasFDerivAt (f ∘ c.param) (ℓ.comp (a.d c z)) z :=
    ℓ.hasFDerivAt.comp z (a.deriv (a.val y) c z hz (a.mem _))
  have hm : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) f (c.param z) := by
    have hy : c.param z ∈ chartSet c := ⟨_,hz,rfl⟩
    obtain ⟨_,_,hd⟩ := readSpec c hy
    have h : reader c (c.param z) = z := by
      obtain ⟨r₀,hr₀⟩ := c.inverse
      rw [← (hr₀ _ (readSpec c hy).1).1,(readSpec c hy).2.1,(hr₀ z hz).1]
    have h' := hder.differentiableAt.mdifferentiableAt
    rw [← h] at h'
    apply (h'.comp (c.param z) hd).congr_of_eventuallyEq
    filter_upwards [c.openImage.eventually_mem hy] with u hu
    exact congrArg f (readSpec c hu).2.1.symm
  have lim := hv.scalarLimit ht hr hm
  rw [FrameVelocity.scalar_field hz hder.differentiableAt,hder.fderiv] at lim
  have hz' : ℓ (a.d c z (patchField W c z)) = 0 := by
    apply tendsto_nhds_unique lim
    apply tendsto_const_nhds.congr'
    filter_upwards with i
    simp only [f,Function.comp_apply,a.preserves (a.mem_kernel.mp (hg i)),sub_self,zero_div]
  rw [hz'] at hℓ
  exact (norm_ne_zero_iff.mpr hn) (by simpa using hℓ.symm)

end AlbaneseMap
end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
