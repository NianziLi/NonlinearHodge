import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneDefect
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
# Holomorphic lift from a scalar Dolbeault solution

A complex primitive of the defect differs from each local potential
by a holomorphic function. Multiplication by i gives the correction
of the orbit connection. Its change of frame is the logarithmic
orbit derivative of the transition function.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
attribute [local instance] projRealModel projRealTower underlying

open Coupling.Global Subfibrations Bochner

open Vanishing.Scalar

variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}
    {ρ : L.Y.carrier → ℝ} {Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier}

local notation "E" => L.Y.model
local notation "Y" => L.Y.carrier
local notation "F" => (V I →L[ℂ] ℂ)
local notation "RI" => 𝓘(ℝ,E)
local notation "CI" => 𝓘(ℂ,E)


open private ChernHamiltonian.log_change from
  NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianLinearSystem

theorem differentiable_sub_of_barPart {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T] {f g : T → ℂ} {x : T}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : barPart (fderiv ℝ f x) = barPart (fderiv ℝ g x)) :
    DifferentiableAt ℂ (fun z => f z - g z) x := by
  apply differentiableAt_complex_of_real (hf.sub hg)
  intro v
  have h := DFunLike.congr_fun he (Complex.I • v)
  rw [barPart_apply,barPart_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,map_neg] at h
  rw [fderiv_sub hf hg,sub_apply,sub_apply,smul_eq_mul]
  linear_combination 2 * h

/-- Connection coefficient corrected by a complex-valued potential. -/
def liftedCoefficient (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)
    (ρ : L.Y.carrier → ℝ) (v : L.G.Lie) (g : L.Y.carrier → ℂ)
    (U : V I →L[ℂ] ℂ) (y : L.Y.carrier) :=
  lineForm (fun t => logNorm c ρ U (flow L v t y)) 0 1 - Complex.I * g y

namespace HyperplaneCurvature

variable (m : HyperplaneCurvature L c ρ Ω) (v : L.G.Lie) (g : L.Y.carrier → ℂ)
    (hs : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℂ) ∞ g)
    (he : ∀ y, barPart (D L.Y.model ℂ g y) = defect L v Ω y)

include m in
private theorem orbit_weight (p y : Y) (U : F) (hy : y ∈ (chartAt E p).source)
    (hu : U (c.lift y) ≠ 0) :
    DifferentiableAt ℝ (fun t => logNorm c ρ U (flow L v t y)) 0 ∧
    lineForm (fun t => logNorm c ρ U (flow L v t y)) 0 1 =
      lineForm (weight c ρ U p) (chartAt E p y) (field L v p (chartAt E p y)) := by
  let e := chartAt E p
  let g := fun t => e (flow L v t y)
  have hg : HasDerivAt g (field L v p (e y)) 0 := by
    have hh := flow_chart_deriv L v p y 0 (by rw [flow_zero]; exact hy)
    rwa [flow_zero] at hh
  have h₀ : g 0 = e y := by simp only [g,flow_zero]
  have hd := m.regular p U (e y) (e.map_source hy) (by rwa [e.left_inv hy])
  have hd' : DifferentiableAt ℝ (weight c ρ U p) (g 0) := by
    rw [h₀]
    exact hd.differentiableAt (by simp)
  have he : (fun t => logNorm c ρ U (flow L v t y)) =ᶠ[𝓝 0] weight c ρ U p ∘ g := by
    have hsy : flow L v 0 y ∈ e.source := by rwa [flow_zero]
    filter_upwards [(flow_holomorphic L v y 0).continuousAt.eventually
      (e.open_source.eventually_mem hsy)] with t ht
    change _ = logNorm c ρ U (e.symm (e (flow L v t y)))
    rw [e.left_inv ht]
  have h₁ := lineForm_comp hg hd'
  rw [h₀] at h₁
  refine ⟨(hd'.comp 0 (hg.differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq he,?_⟩
  rw [← h₁,lineForm,lineForm,he.fderiv_eq]

include m in
theorem coefficient_expression (p y : Y) (U : F) (hy : y ∈ (chartAt E p).source)
    (hu : U (c.lift y) ≠ 0) :
    liftedCoefficient L c ρ v g U y =
      Complex.I * (defectPotential L c ρ v U p (chartAt E p y) - g y) := by
  rw [liftedCoefficient,(m.orbit_weight v p y U hy hu).2,defectPotential,mul_sub,← mul_assoc,
    mul_neg,Complex.I_mul_I,neg_neg,one_mul]

include m hs he in
theorem potential_holomorphic (U : F) (p : Y) (x : E) (hx : x ∈ (chartAt E p).target)
    (hu : U (c.lift ((chartAt E p).symm x)) ≠ 0) :
    DifferentiableAt ℂ (fun z => defectPotential L c ρ v U p z - g ((chartAt E p).symm z)) x := by
  let e := chartAt E p
  have hd := (mdifferentiable_chart (I := RI) p).symm.mdifferentiableAt hx
  have h₁ := hs.mdifferentiable (by simp) (e.symm x)
  have h₂ : DifferentiableAt ℝ (g ∘ e.symm) x :=
    mdifferentiableAt_iff_differentiableAt.mp (h₁.comp x hd)
  have h₃ : fderiv ℝ (fun z => g ((chartAt E p).symm z)) x = (D E ℂ g (e.symm x)).comp (D E E e.symm x) := by
    have eq := mfderiv_comp x h₁ hd
    rw [mfderiv_eq_fderiv] at eq
    exact eq
  refine differentiable_sub_of_barPart ((m.potential_smooth v U p x hx hu).differentiableAt
    (by simp)) h₂ ?_
  rw [m.defect_local v U p x hx hu,h₃,barPart_chart p x hx,he]

include m hs he in
theorem coefficient_holomorphic (U : F) (p : Y) (hu : U (c.lift p) ≠ 0) :
    MDifferentiableAt CI 𝓘(ℂ,ℂ) (liftedCoefficient L c ρ v g U) p := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hp
  have hu' : U (c.lift (e.symm (e p))) ≠ 0 := by rwa [e.left_inv hp]
  have h := (m.potential_holomorphic v g hs he U p (e p) ht hu').const_mul Complex.I
  have hd := mdifferentiableAt_iff_differentiableAt.mpr h
  apply (hd.comp p ((mdifferentiable_chart (I := CI) p).mdifferentiableAt hp)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hp,(c.open_nonzero U).eventually_mem hu] with y hy hy'
  change _ = Complex.I * (defectPotential L c ρ v U p (e y) - g (e.symm (e y)))
  rw [e.left_inv hy]
  exact m.coefficient_expression v g p y U hy hy'

include m in
theorem coefficient_change (U W : F) (y : Y) (hu : U (c.lift y) ≠ 0)
    (hw : W (c.lift y) ≠ 0) :
    liftedCoefficient L c ρ v g W y = liftedCoefficient L c ρ v g U y +
      orbitDeriv L v (fun x => W (c.lift x) / U (c.lift x)) y / (W (c.lift y) / U (c.lift y)) := by
  let f := fun z => W (c.lift z) / U (c.lift z)
  let r := fun t => flow L v t y
  have hr : r 0 = y := flow_zero L v y
  have ht : Tendsto r (𝓝 0) (𝓝 y) := by
    simpa only [flow_zero] using (flow_holomorphic L v y 0).continuousAt.tendsto
  have hf := orbitDeriv_hasDerivAt L v f y (c.section_diff (c.linear_mem W) y U hu)
  have hn : (f ∘ r) 0 ≠ 0 := by
    rw [Function.comp_apply,hr]
    exact div_ne_zero hw hu
  have he : ∀ᶠ t in 𝓝 0, logNorm c ρ W (r t) =
      logNorm c ρ U (r t) + Real.log (‖(f ∘ r) t‖ ^ 2) := by
    filter_upwards [ht.eventually ((c.open_nonzero U).eventually_mem hu),
      ht.eventually ((c.open_nonzero W).eventually_mem hw)] with t hU hW
    exact ChernHamiltonian.log_change U W (r t) hU hW
  have h := lineForm_change (m.orbit_weight v y y U (mem_chart_source _ _) hu).1
    hf.differentiableAt hn he 1
  have d : fderiv ℂ (f ∘ r) 0 1 = orbitDeriv L v f y := hf.deriv
  change lineForm (fun t => logNorm c ρ W (flow L v t y)) 0 1 =
    lineForm (fun t => logNorm c ρ U (flow L v t y)) 0 1 +
      fderiv ℂ (f ∘ r) 0 1 / (f ∘ r) 0 at h
  rw [d,Function.comp_apply,hr] at h
  rw [liftedCoefficient,liftedCoefficient,h]
  change _ = _ + orbitDeriv L v f y / f y
  ring

include m hs he in
theorem sectionDerivative : c.SectionDerivative (flow L v) :=
  sectionDerivative_of_local L c v (liftedCoefficient L c ρ v g)
    (m.coefficient_holomorphic v g hs he) (m.coefficient_change v g)

end HyperplaneCurvature
end NonlinearBKNMorphism.ProjectiveMonodromy
