import ComplexFiberBundle.Geometry.Mabuchi.GluePatchwiseScalarRepresentatives
import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczPatch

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

open Metric

/-- Extend a smooth germ by cutting off inside the original patch. -/
theorem scalar_near [T2Space Y] (c : Patch n Y) (x : Coord n) {U : Set (Coord n)}
    (hU : IsOpen U) (hx : x ∈ U) (hs : U ⊆ c.dom) (f : Coord n → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (V : Set (Coord n)) (v : Scalar n Y), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      EqOn (v.val ∘ c.param) f V := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g := fun z => χ z * f z
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hz))
    have hn : z ∉ tsupport (χ : Coord n → ℝ) := by
      rw [χ.tsupport_eq]
      exact fun h => hz (hsub h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    exact mul_eq_zero_of_left hy _
  have ht : tsupport g ⊆ closedBall x r :=
    (tsupport_mul_subset_left (f := ⇑χ) (g := f)).trans (by rw [χ.tsupport_eq])
  have hc : HasCompactSupport g :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport g) ht
  obtain ⟨v,hv,-⟩ := scalar_of_test c (f := g) ⟨hg,hc,ht.trans (hsub.trans hs)⟩
  have hV : ball x (r/2) ⊆ U :=
    (ball_subset_ball (half_lt_self hr).le).trans (ball_subset_closedBall.trans hsub)
  refine ⟨ball x (r/2),v,isOpen_ball,mem_ball_self (half_pos hr),hV,?_⟩
  intro z hz
  exact (hv z (hs (hV hz))).trans ((congrArg (· * f z)
    (χ.one_of_mem_closedBall (ball_subset_closedBall hz))).trans (one_mul _))

/-- A measurable function having smooth local representatives in each patch
has one smooth representative for Kähler volume. -/
theorem scalar_of_patchwise [CompactSpace Y] [T2Space Y] (ho : Kahler om)
    (u : Y → ℝ) (hu : Measurable u)
    (h : ∀ (c : Patch n Y) (x : Coord n), x ∈ c.dom →
      ∃ (U : Set (Coord n)) (f : Coord n → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ c.dom ∧
        ContDiffOn ℝ ∞ f U ∧ u ∘ c.param =ᵐ[(chartLebesgue n).restrict U] f) :
    ∃ v : Scalar n Y, u =ᵐ[kahlerVolume om] v.val := by
  apply scalar_of_local ho u
  intro y
  obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
  obtain ⟨U,f,hU,hxU,hs,hf,he⟩ := h c x hx
  obtain ⟨V,v,hV,hxV,hsub,hv⟩ := scalar_near c x hU hxU hs f hf
  refine ⟨c.param '' V,v,patch_image_open c hV (hsub.trans hs),⟨x,hxV,rfl⟩,
    ae_patch ho c hV (hsub.trans hs) hu ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he,
    ae_restrict_mem hV.measurableSet] with z hz hzV
  exact hz.trans (hv hzV).symm

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
