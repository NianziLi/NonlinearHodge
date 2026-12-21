import NonlinearBKNMorphism.Examples.Morphisms.NoncompactHarmonic
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactTargetCharts
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed
import NonlinearBKNMorphism.Cohomology.Transgression.ChartDescent

/-!
# Example 6.13 with both harmonic bundles

The preferred source metric has fundamental form equal to the sum of the
closed coupling form and the area pulled back from the square torus.
Consequently the smoothness and closed-power assumptions of the anomaly
formula hold. The source is noncompact and the implication from flatness
to the Higgs equation fails for the descended Weierstrass map.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Elliptic Translation DegreeChange Sections Graphs Graphs.Hamiltonian
open Coupling.Global Bochner
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

attribute [local instance] chartsModule chartsTower

/-- The area on the square torus, in its preferred tangent coordinates. -/
def baseArea : Subfibrations.TwoForm ℂ Torus := fun _ => Examples.Square.areaForm

private theorem baseArea_plot (s : Torus) :
    plot baseArea (chartAt ℂ s).symm = fun _ => Examples.Square.areaForm := by
  funext z
  apply two_ext
  intro a b
  rw [plot_eval, show ⇑(chartAt ℂ s).symm = πT from sheet_symm (center s),
    torusProjection_derivative, torusProjection_derivative]
  rfl

theorem baseArea_regular : Subfibrations.SmoothTwo baseArea ∧ Subfibrations.ClosedTwo baseArea := by
  have h (s : Torus) : ContDiffOn ℝ ∞ (plot baseArea (chartAt ℂ s).symm) (chartAt ℂ s).target := by
    rw [baseArea_plot]
    exact contDiffOn_const
  refine ⟨smoothTwo_of_charts (chartAt ℂ) (fun _ => mem_chart_source _ _)
    (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm) h,
    closedTwo_of_charts (chartAt ℂ) (fun _ => mem_chart_source _ _)
      (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm) h ?_⟩
  intro s z _
  rw [baseArea_plot, extDeriv, fderiv_fun_const]
  apply ContinuousAlternatingMap.ext
  intro a
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)
local notation "X₁" => Source q h₀ h₁
local notation "P₁" => sourceBundle q h₀ h₁
local notation "proj₁" => projection q h₀ h₁
local notation "H₁" => metricConnection q h₀ h₁
local notation "θ₁" => sourceAlmostHiggs q h₀ h₁
local notation "θ₁bar" => sourceThetaBar q h₀ h₁
local notation "q₁" => sourceHarmonicCharts q h₀ h₁
local notation "q₂" => targetHarmonicCharts
local notation "F₀" => descended q h₀ h₁

/-- The same Hermitian pairing, now indexed by the complex structure
induced by the real metric connection. -/
def sourcePowerMetric (x : X₁) : Graphs.Hermitian _ ((Graphs.inducedJ P₁ H₁).J x) where
  form := (sourceHermitian q h₀ h₁ x).form
  linear_I v w := by
    rw [← source_induced q h₀ h₁ x w]
    exact (sourceHermitian q h₀ h₁ x).linear_I v w
  symm := (sourceHermitian q h₀ h₁ x).symm
  pos := (sourceHermitian q h₀ h₁ x).pos

local notation "b₁" => sourcePowerMetric q h₀ h₁
local notation "Ω₁" => SourcePower.fundamental (P := P₁) H₁ b₁

theorem source_fundamental :
    Ω₁ = Subfibrations.pullTwo (ℂ × ℂ) proj₁ baseArea + omega q h₀ h₁ := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro a
  have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
  rw [ha]
  let u : ℂ × ℂ := a 0
  let v : ℂ × ℂ := a 1
  change ((sourceHermitian q h₀ h₁ x).form u v).im =
    Subfibrations.pullTwo (ℂ × ℂ) proj₁ baseArea x ![u,v] + omega q h₀ h₁ x ![u,v]
  erw [sourceHermitian_im,Subfibrations.pullTwo_apply]
  exact congrArg (· + omega q h₀ h₁ x ![u,v]) (Examples.Square.areaForm_apply _ _).symm

theorem source_power_regular :
    SourcePower.Regular (P := P₁) H₁ b₁ ∧ Subfibrations.ClosedTwo Ω₁ := by
  have hs : Subfibrations.SmoothTwo (Subfibrations.pullTwo (ℂ × ℂ) proj₁ baseArea) :=
    Subfibrations.SmoothTwo.pull (projection_smooth q h₀ h₁ ℝ) baseArea_regular.1
  have hc : Subfibrations.ClosedTwo (Subfibrations.pullTwo (ℂ × ℂ) proj₁ baseArea) :=
    Subfibrations.ClosedTwo.pull (projection_smooth q h₀ h₁ ℝ) baseArea_regular.2
  obtain ⟨ha,hb⟩ := smooth_closed q h₀ h₁
  erw [SourcePower.regular_iff_smooth,source_fundamental]
  rw [← one_smul ℝ (omega q h₀ h₁)]
  exact ⟨Subfibrations.SmoothTwo.addScaled hs ha 1,
    Subfibrations.ClosedTwo.addScaled hc hb hs ha 1⟩

theorem source_power_closed (m : ℕ) : ClosedPowerOn Ω₁ m := by
  obtain ⟨hs,hc⟩ := source_power_regular q h₀ h₁
  exact closedPowerOn_of_closed ((SourcePower.regular_iff_smooth (P := P₁) H₁ b₁).mp hs) hc m

/-- Both sides use the chart data of the harmonic bundles, including
the induced complex structures and the horizontal lifts shifted by the
actual Higgs fields. -/
theorem example_6_13_harmonic :
    ¬ CompactSpace X₁ ∧
    (∀ x, ((q₁).presentation x).Flat ∧ ((q₁).presentation x).Higgs) ∧
    (∀ z, ((q₂).presentation z).Flat ∧ ((q₂).presentation z).Higgs) ∧
    (q₁).coupling = omega q h₀ h₁ ∧ (q₂).coupling = targetForm ∧
    SourcePower.Regular (P := P₁) H₁ b₁ ∧
    ClosedPowerOn Ω₁ (SmoothMorphism.sourceDim ℂ ℂ - 1) ∧
    (F₀).FiberwiseHolomorphic ∧
    (F₀).IsFlat (shiftedHorizontal P₁ H₁ θ₁ θ₁bar (q₁).conjugate)
      (shiftedHorizontal targetBundle productConnection targetAlmostHiggs 0 (q₂).conjugate) ∧
    ¬ (F₀).Pseudoholomorphic (Graphs.inducedJ P₁ H₁)
        (Graphs.inducedJ targetBundle productConnection) ∧
    ¬ (F₀).IsHiggs (Graphs.inducedJ P₁ H₁) (Graphs.inducedJ targetBundle productConnection)
      (realHiggs P₁ θ₁) (realHiggs targetBundle targetAlmostHiggs) := by
  obtain ⟨hn,hf,hflat,hc,hh⟩ := example_6_13_bundles q h₀ h₁
  refine ⟨hn,fun x => ⟨(q₁).flat x,(q₁).higgs x⟩,target_harmonic,
    source_coupling q h₀ h₁,target_coupling,(source_power_regular q h₀ h₁).1,
    source_power_closed q h₀ h₁ _,hf,?_,?_,?_⟩
  · erw [source_shifted,target_shifted]
    exact hflat
  · erw [source_inducedJ,target_inducedJ]
    exact hc
  · erw [source_inducedJ,target_inducedJ,source_realHiggs,target_realHiggs]
    exact hh

end NonlinearBKNMorphism.GraphDegree.Noncompact
