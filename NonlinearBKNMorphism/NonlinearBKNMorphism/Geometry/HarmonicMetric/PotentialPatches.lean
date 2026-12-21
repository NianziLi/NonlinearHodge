import NonlinearBKNMorphism.Geometry.HarmonicMetric.KahlerPatches
import NonlinearBKNMorphism.Cohomology.Sections.ExactForms

/-!
# Global real potentials on the original manifold

The primitive on smooth real plots supplies the smooth covector field
on the atlas. The pullback formula for the Levi form restores the
convention dᶜu = −du ∘ J, twice the convention on the patches.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Potential
open Filter Set Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {Z Y E : Type}
  [TopologicalSpace Z] [ChartedSpace (Coord n) Z] [MeasurableSpace Z]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (e : Z ≃ Y) (he : MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,E) e)
  (hr : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Coord n) e.symm)

local notation "V" => Coord n

variable {α : TwoForm E Y} {η : Y → E →L[ℝ] ℝ}

def covectors (η : Y → E →L[ℝ] ℝ) : OneForm n Z :=
  fun c => plotOne η (param e c)

include he in
theorem covectors_smooth (hη : PrimitiveOf η α) :
    SmoothCovectorField (covectors (n := n) e η) := by
  refine ⟨fun c _ x hx => (hη.plot c.openDom (param_smooth e he c) x hx).1,?_⟩
  intro c d _ _ x hx hi v
  obtain ⟨ht,hd,h⟩ := transition_data c d hx hi
  have heq : param e c =ᶠ[𝓝 x] param e d ∘ changeParam c d :=
    h.mono (fun _ hy => congrArg e hy)
  change (plotOne η (param e d) (changeParam c d x)).comp
    (fderiv ℝ (changeParam c d) x) v = plotOne η (param e c) x v
  rw [← plotOne_comp η (param_diff e he d ht) (hd.restrictScalars ℝ)]
  unfold plotOne D
  rw [heq.mfderiv_eq,heq.eq_of_nhds]
  rfl

omit [IsManifold 𝓘(ℂ,V) ∞ Z] in
include he in
theorem covectors_ext (hη : PrimitiveOf η α) (c : Patch n Z) {x : V}
    (hx : x ∈ c.dom) (v w : V) :
    localExterior (covectors e η c) x v w =
      val α (param e c x) ![D V E (param e c) x v,D V E (param e c) x w] :=
  ((hη.plot c.openDom (param_smooth e he c) x hx).2 v w).trans (plot_eval _ _ _ _)

omit [IsManifold 𝓘(ℂ,V) ∞ Z] in
include he in
theorem covectors_type (hη : PrimitiveOf η α) (ht : TypeEleven (baseComplex E Y) α)
    (c : Patch n Z) (x : V) (hx : x ∈ c.dom) (v w : V) :
    localExterior (covectors e η c) x (Complex.I • v) (Complex.I • w) =
      localExterior (covectors e η c) x v w := by
  rw [covectors_ext e he hη c hx,covectors_ext e he hη c hx,
    param_complex e he c hx,param_complex e he c hx]
  exact ht _ _ _

variable [T2Space Z] [CompactSpace Z] [BorelSpace Z]

include he hr in
theorem potential_on_equiv (Ω : TwoForm E Y)
    (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω) (hc : ClosedTwo Ω)
    (hex : ExactTwo α) (ht : TypeEleven (baseComplex E Y) α) :
    ∃ u : Y → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧
      ∀ y a b, val (Subfibrations.ddc E u) y ![a,b] = 2 * val α y ![a,b] := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  obtain ⟨η,hη⟩ := hex
  obtain ⟨u,hu,hdd⟩ := exactRealPotential (patched_kahler e he hr Ω hΩ hc)
    (covectors_smooth e he hη) (covectors_type e he hη ht)
  suffices h : ∀ y, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (u ∘ e.symm) y ∧
      ∀ a b, val (Subfibrations.ddc E (u ∘ e.symm)) y ![a,b] = 2 * val α y ![a,b] from
    ⟨_,fun y => (h y).1,fun y => (h y).2⟩
  intro y
  obtain ⟨c,hs,hy⟩ := smoothPatchCover (n := n) (e.symm y)
  let g : Y → V := reader c ∘ e.symm
  have hx : g y ∈ c.dom := (readSpec c hy).1
  have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,V) ∞ g y :=
    (hs.2.contMDiffAt (c.openImage.mem_nhds hy)).comp y (holomorphic_smooth hr y)
  have hgr := smoothAt_of_complex hg
  have hk : ContDiffAt ℝ ∞ (u ∘ c.param) (g y) :=
    (hu.2 c).contDiffAt (c.openDom.mem_nhds hx)
  have hinv : c.param ∘ g =ᶠ[𝓝 y] e.symm := by
    filter_upwards [(hr y).continuousAt.preimage_mem_nhds (c.openImage.mem_nhds hy)]
      with t ht using (readSpec c ht).2.1
  have hu' : u ∘ e.symm =ᶠ[𝓝 y] (u ∘ c.param) ∘ g :=
    hinv.mono fun _ h => congrArg u h.symm
  refine ⟨((contMDiffAt_iff_contDiffAt.mpr hk).comp y hgr).congr_of_eventuallyEq hu',?_⟩
  have hl : param e c ∘ g =ᶠ[𝓝 y] id :=
    hinv.mono fun _ h => (congrArg e h).trans (e.apply_symm_apply _)
  have hj := mfderiv_comp y (param_diff e he c hx) (hgr.mdifferentiableAt (by simp))
  rw [hl.mfderiv_eq,mfderiv_id] at hj
  have heq (a : E) : D V E (param e c) (g y) (D E V g y a) = a :=
    (DFunLike.congr_fun hj a).symm
  intro a b
  have hv := (hdd c _ hx (D E V g y a) (D E V g y b)).trans
    (covectors_ext e he hη c hx _ _)
  have h0 : param e c (g y) = y := hl.eq_of_nhds
  rw [heq,heq,h0] at hv
  have hd := ddc_local hu' hk hg hgr
  change val (Subfibrations.ddc E (u ∘ e.symm)) y =
    (levi (u ∘ c.param) (g y)).compContinuousLinearMap (D E V g y) at hd
  rw [hd,eval_comp,levi_apply hk,← hv]
  unfold NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback.ddc
  ring

end NonlinearBKNMorphism.Polarized.Potential

