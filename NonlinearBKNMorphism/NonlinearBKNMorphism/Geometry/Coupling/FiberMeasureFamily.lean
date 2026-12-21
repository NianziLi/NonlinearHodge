import NonlinearBKNMorphism.Geometry.Coupling.SmoothMeasureFamily
import NonlinearBKNMorphism.Geometry.Coupling.FiberMean
import NonlinearBKNMorphism.Cohomology.Sections.PowerPairing
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Smooth variation of Hermitian fiber measures

In a real coordinate chart the quotient of the top exterior powers is
the metric volume ratio. The denominator never vanishes, so smoothness
of the two-form in the parameter and the fiber implies joint smoothness
of this ratio. A family of fiber slices supplies these chart coefficients
by restriction of a single smooth form on the total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open Bochner Global Filter Set MeasureTheory
open scoped Manifold Topology ContDiff

variable {B V Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]
    {U : Set B}

local instance fiberMeasureFamilySmooth : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance fiberMeasureFamilyRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

local notation "m" => Module.finrank ℂ V

namespace SmoothMeasureFamily

variable (ho : IsOpen U) (Ω : B → Subfibrations.TwoForm V Y)
    (hΩ : ∀ s, Subfibrations.Hermitian (baseComplex V Y) (Ω s))
    (hs : ∀ y, ContDiffOn ℝ ∞
      (fun p : B × V => plot (Ω p.1) (chartAt V y).symm p.2)
      (U ×ˢ (chartAt V y).target))

include ho hs

/-- Joint smoothness of the volume ratio with respect to any fixed
positive Hermitian reference form on the same complex manifold. -/
theorem hermitian_ratio {Ψ : Subfibrations.TwoForm V Y}
    (hΨ : Subfibrations.Hermitian (baseComplex V Y) Ψ) :
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞
      (fun p : B × Y => (baseMetric Ψ hΨ).ratio (baseMetric (Ω p.1) (hΩ p.1))
        (realReference V) m p.2) (U ×ˢ univ) := by
  rintro ⟨s,y⟩ ⟨hu,_⟩
  let e := chartAt V y
  let b := realReference V
  have hy : y ∈ e.source := mem_chart_source _ _
  have hz := e.map_source hy
  let N := fun p : B × V => fieldIn (formPower (Ω p.1) m) y p.2 b
  let R := fun z : V => fieldIn (formPower Ψ m) y z b
  have hn : ContDiffAt ℝ ∞ N (s,e y) := by
    have h := (hs y).contDiffAt ((ho.prod e.open_target).mem_nhds
      (show (s,e y) ∈ U ×ˢ e.target from ⟨hu,hz⟩))
    simp only [N, formPower_fieldIn]
    exact (ContinuousAlternatingMap.apply ℝ V ℝ b).contDiff.contDiffAt.comp _
      (contDiffAt_exteriorPower h m)
  have hr : ContDiffAt ℝ ∞ R (e y) := by
    have h := contDiffOn_powerPlot hΨ.1 m e.open_target contMDiffOn_chart_symm
    simp only [R, formPower_fieldIn]
    exact (ContinuousAlternatingMap.apply ℝ V ℝ b).contDiff.contDiffAt.comp _
      (h.contDiffAt (e.open_target.mem_nhds hz))
  have hne (z : V) (h : z ∈ e.target) : R z ≠ 0 := by
    apply abs_pos.mp
    rw [show |R z| = _ from (formPower_density hΨ (unitaryFrame_spec _ hΨ) b y z h).2]
    exact (baseMetric Ψ hΨ).density_pos b m y _ (e.map_target h)
  have hq : ContDiffAt ℝ ∞ (fun p : B × V => N p / R p.2) (s,e y) :=
    hn.div (hr.comp (f := (Prod.snd : B × V → V)) (s,e y) contDiffAt_snd) (hne _ hz)
  have he : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e y :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy)
  have hj : ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) ∞
      (fun p : B × Y => (p.1,e p.2)) (s,y) :=
    contMDiffAt_fst.prodMk_space (he.comp (s,y) contMDiffAt_snd)
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_iff_contDiffAt.mpr hq).comp (s,y) hj).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (e.open_source.eventually_mem hy)] with p hp
  have h := formPower_ratio hΨ (hΩ p.1) b rfl y (e p.2) (e.map_source hp)
  rw [e.left_inv hp] at h
  exact ((div_eq_iff (hne _ (e.map_source hp))).mpr h).symm

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompactSpace Y] [Nonempty Y]

/-- A smooth family of positive Hermitian forms has smooth top-power
measures. Closedness is unnecessary for this conclusion. -/
theorem of_hermitian :
    SmoothMeasureFamily V U (fun s => wedgeVolume (Ω s) (hΩ s)) := by
  let g := fun s => baseMetric (Ω s) (hΩ s)
  let b := realReference V
  have he (s : B) : wedgeVolume (Ω s) (hΩ s) = (g s).volume b m :=
    (wedgeVolume_eq_metric (hΩ s)).trans ((g s).volume_basis _ _ b)
  have hf (s : B) : IsFiniteMeasure ((g s).volume b m) := by
    have := (g s).locallyFinite b m
    infer_instance
  refine ⟨fun s _ => ?_, fun s _ => ?_, (g 0).volume b m,
    fun s y => (g 0).ratio (g s) b m y, hf 0, hermitian_ratio ho Ω hΩ hs (hΩ 0), ?_⟩
  · rw [he]
    exact hf s
  · rw [he]
    have : ((g s).volume b m).IsOpenPosMeasure := (g s).openPos _ _
    exact NeZero.ne _
  · intro s _ f _
    rw [he]
    exact (g 0).integral_ratio (g s) b m f

end SmoothMeasureFamily

namespace Global.FiberSlice

variable {A X S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace X] [ChartedSpace A X]
    {f : X → S} {i : B → S} {W : Subfibrations.TwoForm A X}
    [FiniteDimensional ℝ B] (F : ∀ s, FiberSlice V Y f (i s) W)
    (ho : IsOpen U) (hw : Subfibrations.SmoothTwo W)
    (hs : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,A) ∞
      (fun p : B × Y => (F p.1).incl p.2) (U ×ˢ univ))

include ho hw hs

/-- The coefficients of the fiber forms are restrictions of a smooth
plot of the ambient two-form to the vertical directions. -/
theorem smooth_family_chart (y : Y) :
    ContDiffOn ℝ ∞ (fun p : B × V => plot (F p.1).omega (chartAt V y).symm p.2)
      (U ×ˢ (chartAt V y).target) := by
  let e := chartAt V y
  let J := fun p : B × V => (F p.1).incl (e.symm p.2)
  have hJ : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,A) ∞ J (U ×ˢ e.target) := by
    have h₁ : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ Prod.fst (U ×ˢ e.target) :=
      contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
    have h₂ : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ Prod.snd (U ×ˢ e.target) :=
      contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
    have h₃ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target := contMDiffOn_chart_symm
    exact hs.comp (h₁.prodMk (h₃.comp h₂ (fun _ h => h.2))) (fun _ h => ⟨h.1, mem_univ _⟩)
  let L := ContinuousLinearMap.inr ℝ B V
  let R := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) L
  have hreg := (regularity_plot hw (ho.prod e.open_target) hJ).1
  apply (R.contDiff.comp_contDiffOn hreg).congr
  rintro ⟨s,z⟩ ⟨hu,hz⟩
  have ht : (s,z) ∈ U ×ˢ e.target := ⟨hu,hz⟩
  have hmk : HasFDerivAt (Prod.mk s) L z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hj := (hJ.contMDiffAt ((ho.prod e.open_target).mem_nhds ht)).mdifferentiableAt (by simp)
  have hc := plot_comp W (f := Prod.mk s) (z := z) hj hmk.differentiableAt
  rw [hmk.fderiv] at hc
  refine Eq.trans ?_ hc
  have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.symm z :=
    (mdifferentiable_chart _).symm.mdifferentiableAt hz
  have hi : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) (F s).incl (e.symm z) :=
    ((F s).smooth _).mdifferentiableAt (by simp)
  change plot (Subfibrations.pullTwo V (F s).incl W) e.symm z =
    plot W ((F s).incl ∘ e.symm) z
  unfold plot Subfibrations.pullTwo D
  rw [mfderiv_comp z hi he]
  rfl

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompactSpace Y] [Nonempty Y]

/-- Jointly smooth slice inclusions give a smooth family of the
intrinsic measures used for fiber integration. -/
theorem smoothMeasureFamily :
    SmoothMeasureFamily V U (fun s => (F s).measure) :=
  SmoothMeasureFamily.of_hermitian ho (fun s => (F s).omega) (fun s => (F s).positive)
    (smooth_family_chart F ho hw hs)

end Global.FiberSlice
end NonlinearBKNMorphism.Coupling

