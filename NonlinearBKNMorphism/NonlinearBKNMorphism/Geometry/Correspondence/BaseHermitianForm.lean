import NonlinearBKNMorphism.Geometry.Correspondence.BaseRoot
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# Fundamental form of the metric constructed by fiber integration

The metric in Remark 5.36 is given on the tangent spaces, with
smoothness and the divergence equation specified in a volume atlas.
Here we construct its real fundamental form. Both smoothness and
closedness of a power can be verified in this same atlas.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff
open private plot_in_chart from NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {σ : Measure S} {τ : Measure B} {A : VolumeAtlas σ τ}
    {Ω : Subfibrations.TwoForm B S}

namespace VolumeAtlas.Regular

/-- Smoothness of the coordinate two-forms implies smoothness on all plots. -/
theorem smoothTwo (ha : A.Regular)
    (h : ∀ i y, y ∈ (A.patch i).chart.target →
      ContDiffAt ℝ ∞ (plot Ω (A.patch i).chart.symm) y) :
    Subfibrations.SmoothTwo Ω := by
  intro n p U ho hp x hx
  obtain ⟨i,hi⟩ := A.covers (p x)
  let c := (A.patch i).chart
  let q := c ∘ p
  have hq : ContDiffAt ℝ ∞ q x :=
    (((ha.forward i).contMDiffAt (c.open_source.mem_nhds hi)).comp x
      (hp.contMDiffAt (ho.mem_nhds hx))).contDiffAt
  have he : Subfibrations.onPlot Ω p =ᶠ[𝓝 x] fun z =>
      (plot Ω c.symm (q z)).compContinuousLinearMap (fderiv ℝ q z) := by
    filter_upwards [ho.mem_nhds hx, (hp.contMDiffAt (ho.mem_nhds hx)).continuousAt
      (c.open_source.mem_nhds hi)] with z hz hc
    exact plot_in_chart c (ha.forward i) (ha.inverse i) hc (hp.contMDiffAt (ho.mem_nhds hz))
  have hd := (contMDiffAt_iff_contDiffAt.mpr (hq.fderiv_right (m := ∞) (by simp)))
    |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
  have hu := contMDiffAt_iff_contDiffAt.mpr ((h i (q x) (c.map_source hi)).comp x hq)
  exact ((contMDiffAt_iff_contDiffAt.mp (hd.clm_apply hu)).congr_of_eventuallyEq he).contDiffWithinAt

/-- An arbitrary regular volume atlas suffices for the closed-power test. -/
theorem closedPowerOn [FiniteDimensional ℝ B] {m : ℕ}
    (ha : A.Regular) (hΩ : Subfibrations.SmoothTwo Ω)
    (hd : ∀ i y, y ∈ (A.patch i).chart.target →
      extDeriv (powerPlot Ω m (A.patch i).chart.symm) y = 0) :
    ClosedPowerOn Ω m := by
  intro n p U ho hp x hx
  obtain ⟨i,hi⟩ := A.covers (p x)
  let c := (A.patch i).chart
  let q := c ∘ p
  have hq : ContDiffAt ℝ ∞ q x :=
    (((ha.forward i).contMDiffAt (c.open_source.mem_nhds hi)).comp x
      (hp.contMDiffAt (ho.mem_nhds hx))).contDiffAt
  have he : powerPlot Ω m p =ᶠ[𝓝 x] fun z =>
      (powerPlot Ω m c.symm (q z)).compContinuousLinearMap (fderiv ℝ q z) := by
    filter_upwards [ho.mem_nhds hx, (hp.contMDiffAt (ho.mem_nhds hx)).continuousAt
      (c.open_source.mem_nhds hi)] with z hz hc
    unfold powerPlot
    rw [plot_in_chart c (ha.forward i) (ha.inverse i) hc (hp.contMDiffAt (ho.mem_nhds hz)),
      exteriorPower_comp]
    rfl
  have g := extDeriv_pullback
    (differentiableAt_powerPlot hΩ m c.open_target (ha.inverse i) (q x) (c.map_source hi))
    hq (by simp)
  rw [he.extDeriv_eq, g, hd i (q x) (c.map_source hi)]
  exact ContinuousAlternatingMap.ext fun _ => rfl

end VolumeAtlas.Regular

namespace BaseHermitian

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℝ B]
    (b : S → BaseHermitian B)

/-- The tangent-space two-form is the imaginary part, since our convention
for the Hermitian pairing is complex linearity in its second entry. -/
def asTwoForm : Subfibrations.TwoForm B S :=
  fun s => alternating (T := B) (b s).fundamentalForm (by
    intro u
    change ((b s).form u u).im = 0
    have hu := congrArg Complex.im ((b s).symm u u)
    simp at hu
    linarith)

omit [MeasurableSpace B] [MeasurableSpace S] in
theorem form_apply (s : S) (u v : B) :
    val (asTwoForm b) s ![u,v] = ((b s).form u v).im := rfl

theorem plot_form (A : VolumeAtlas σ τ) (i : Fin A.count) (y u v : B) :
    plot (asTwoForm b) (A.patch i).chart.symm y ![u,v] = (coord b A i y u v).im := by
  rw [plot_eval, form_apply]
  rfl

theorem fundamental_eq_plot (A : VolumeAtlas σ τ) (i : Fin A.count) (y : B)
    (j l : Fin A.dim) :
    fundamental b A i y j l =
      plot (asTwoForm b) (A.patch i).chart.symm y ![A.basis j,A.basis l] :=
  (plot_form b A i y _ _).symm

omit [MeasurableSpace B] [MeasurableSpace S] in
theorem form_type : Subfibrations.TypeEleven (baseComplex B S) (asTwoForm b) := by
  intro s u v
  let J := (Complex.I • LinearMap.id : B →ₗ[ℝ] B)
  let a : B := u
  let d : B := v
  change ((b s).form (J a) (J d)).im = ((b s).form a d).im
  rw [(b s).linear_I, (b s).symm (J a) d, (b s).linear_I, (b s).symm d a]
  simp

omit [MeasurableSpace B] [MeasurableSpace S] in
theorem form_positive (s : S) (u : B) (hu : u ≠ 0) :
    0 < val (asTwoForm b) s ![u,Complex.I • u] := by
  let J := (Complex.I • LinearMap.id : B →ₗ[ℝ] B)
  change 0 < ((b s).form u (J u)).im
  rw [(b s).linear_I, Complex.I_mul_im]
  exact (b s).pos u hu

variable {b}

/-- Regularity in a single coordinate patch, with no closedness required. -/
theorem BalancedIn.smooth_plot (hb : BalancedIn b A) (i : Fin A.count)
    (y : B) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ ∞ (plot (asTwoForm b) (A.patch i).chart.symm) y := by
  apply contDiffAt_of_exterior_eval
  intro v
  have hv : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  simp only [plot_form]
  exact Complex.imCLM.contDiff.contDiffAt.comp y (hb.smooth i y hy (v 0) (v 1))

theorem BalancedIn.hermitian (hb : BalancedIn b A) :
    Subfibrations.Hermitian (baseComplex B S) (asTwoForm b) :=
  ⟨hb.regular.smoothTwo hb.smooth_plot,form_type b,
    fun z hz => form_positive b z.1 z.2 hz⟩

end BaseHermitian
end NonlinearBKNMorphism.Bochner
