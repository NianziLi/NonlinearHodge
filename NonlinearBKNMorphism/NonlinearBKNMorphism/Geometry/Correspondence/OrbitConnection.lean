import NonlinearBKNMorphism.Geometry.Correspondence.OrbitGenerator
import NonlinearBKNMorphism.Geometry.Correspondence.LineLogMetric
import NonlinearBKNMorphism.Geometry.Correspondence.PrequantumHolomorphic
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneSections

/-!
# A holomorphic infinitesimal lift along a Hamiltonian orbit

Contract the connection of the hyperplane metric with the orbit field.
Subtracting the imaginary moment makes this coefficient holomorphic.
On changing the homogeneous denominator, the coefficient acquires the
logarithmic derivative of the change of frame.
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
variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}

attribute [local instance] projRealModel projRealTower

theorem lineForm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {φ : E → ℝ} {p : ℂ → E}
    {w : E} (hp : HasDerivAt p w 0) (hf : DifferentiableAt ℝ φ (p 0)) :
    lineForm (φ ∘ p) 0 1 = lineForm φ (p 0) w := by
  have h := hf.hasFDerivAt.comp 0 (hp.hasFDerivAt.restrictScalars ℝ)
  rw [lineForm_apply,lineForm_apply,h.fderiv]
  simp [ContinuousLinearMap.comp_apply]

local notation "F" => (V I →L[ℂ] ℂ)
local notation "Y" => L.Y.carrier
local notation "E" => L.Y.model

/-- A squared Hermitian norm on the hyperplane line, recorded as the
logarithm of its density in the chosen representatives. -/
def logNorm (c : Coordinates L.Y I) (ρ : Y → ℝ) (U : F) (y : Y) :=
  ρ y + Real.log (‖U (c.lift y)‖ ^ 2)

def weight (c : Coordinates L.Y I) (ρ : Y → ℝ) (U : F) (p : Y) :=
  logNorm c ρ U ∘ (chartAt E p).symm

/-- The moment equation for the real form i times the curvature of
the Chern connection. The metric need not be the Fubini–Study one. -/
structure ChernHamiltonian (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)
    (ρ : L.Y.carrier → ℝ) (v : L.G.Lie) (h : L.Y.carrier → ℝ) : Prop where
  smooth : ∀ p (U : V I →L[ℂ] ℂ) x, x ∈ (chartAt L.Y.model p).target →
    U (c.lift ((chartAt L.Y.model p).symm x)) ≠ 0 →
    ContDiffAt ℝ 2 (weight c ρ U p) x
  diff : ∀ p x, x ∈ (chartAt L.Y.model p).target →
    DifferentiableAt ℝ (h ∘ (chartAt L.Y.model p).symm) x
  contract : ∀ p (U : V I →L[ℂ] ℂ) x, x ∈ (chartAt L.Y.model p).target →
    U (c.lift ((chartAt L.Y.model p).symm x)) ≠ 0 →
    let A := lineForm (weight c ρ U p)
    ∀ w : L.Y.model,
      (fderiv ℝ A x w) (field L v p x) - (fderiv ℝ A x (field L v p x)) w =
        Complex.I * (fderiv ℝ (h ∘ (chartAt L.Y.model p).symm) x w : ℂ)

namespace ChernHamiltonian



/-- Compute the connection coefficient on the orbit itself, so that
the definition does not involve a choice of source chart. -/
def coefficient (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)
    (ρ : L.Y.carrier → ℝ) (v : L.G.Lie) (h : L.Y.carrier → ℝ)
    (U : F) (y : L.Y.carrier) :=
  lineForm (fun t => logNorm c ρ U (flow L v t y)) 0 1 - Complex.I * (h y : ℂ)

variable {ρ : L.Y.carrier → ℝ} {h : L.Y.carrier → ℝ} {v : L.G.Lie}
    (m : ChernHamiltonian L c ρ v h)

include m in
theorem expression (p y : Y) (U : F) (hy : y ∈ (chartAt E p).source)
    (hu : U (c.lift y) ≠ 0) :
    coefficient L c ρ v h U y =
      lineForm (weight c ρ U p) (chartAt E p y) (field L v p (chartAt E p y)) -
        Complex.I * (h y : ℂ) := by
  let e := chartAt E p
  let g := fun t => e (flow L v t y)
  have hg : HasDerivAt g (field L v p (e y)) 0 := by
    have hh := flow_chart_deriv L v p y 0 (by rw [flow_zero]; exact hy)
    rwa [flow_zero] at hh
  have h₀ : g 0 = e y := by simp only [g,flow_zero]
  have hd := m.smooth p U (e y) (e.map_source hy) (by rwa [e.left_inv hy])
  have hd' : DifferentiableAt ℝ (weight c ρ U p) (g 0) := by
    rw [h₀]
    exact hd.differentiableAt (by decide)
  have he : (fun t => logNorm c ρ U (flow L v t y)) =ᶠ[𝓝 0] weight c ρ U p ∘ g := by
    have hsy : flow L v 0 y ∈ e.source := by rwa [flow_zero]
    filter_upwards [(flow_holomorphic L v y 0).continuousAt.eventually
      (e.open_source.eventually_mem hsy)] with t ht
    change _ = logNorm c ρ U (e.symm (e (flow L v t y)))
    rw [e.left_inv ht]
  have h₁ := lineForm_comp hg hd'
  rw [h₀] at h₁
  unfold coefficient
  rw [← h₁,lineForm,lineForm,he.fderiv_eq]

include m in
theorem holomorphic (U : F) (p : Y) (hu : U (c.lift p) ≠ 0) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) (coefficient L c ρ v h U) p := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hp
  have hu' : U (c.lift (e.symm (e p))) ≠ 0 := by rwa [e.left_inv hp]
  have ha := hamiltonian_coefficient (lineForm (weight c ρ U p)) (field L v p) (h ∘ e.symm)
    (e p) (lineForm_diff (m.smooth p U _ ht hu')) (field_diff L v p ht)
    (m.diff p _ ht) (m.contract p U _ ht hu')
  have hd := mdifferentiableAt_iff_differentiableAt.mpr ha
  apply (hd.comp p ((mdifferentiable_chart (I := 𝓘(ℂ,E)) p).mdifferentiableAt hp)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hp,(c.open_nonzero U).eventually_mem hu] with y hy hy'
  simp only [Function.comp_apply,e.left_inv hy]
  exact m.expression p y U hy hy'

end ChernHamiltonian
end NonlinearBKNMorphism.ProjectiveMonodromy
