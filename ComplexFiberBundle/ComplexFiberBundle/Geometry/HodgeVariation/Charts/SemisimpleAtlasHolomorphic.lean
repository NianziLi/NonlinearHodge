import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleIntegrableAtlas
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative

/-! # Holomorphic maps to and from a new complex atlas -/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.IntegrableAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2000000

universe u v

attribute [local instance] Submersion.underlyingRealManifold

variable {M : ComplexManifold.{u}} {K : M.carrier → M.model →ₗ[ℝ] M.model}
  (a : IntegrableAtlas M K) (N : ComplexManifold.{v})

local notation "IM" => 𝓘(ℝ,M.model)
local notation "IN" => 𝓘(ℝ,N.model)
local notation "JM" => 𝓘(ℂ,a.manifold.model)
local notation "JN" => 𝓘(ℂ,N.model)

/-- A real coordinate chart and a map to a complex vector space with
the same Cauchy–Riemann law give a complex differentiable expression. -/
private theorem holomorphic_coordinate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (e : OpenPartialHomeomorph M.carrier M.model) (x : M.carrier) (hx : x ∈ e.source)
    (he : MDifferentiableAt IM IM e x) (hi : MDifferentiableAt IM IM e.symm (e x))
    (J : M.model → M.model) (g : M.carrier → E)
    (hg : MDifferentiableAt IM 𝓘(ℝ,E) g x)
    (le : ∀ v : M.model, mfderiv IM IM e x (J v) =
      Complex.I • (show M.model from mfderiv IM IM e x v))
    (lg : ∀ v : M.model, mfderiv IM 𝓘(ℝ,E) g x (J v) =
      Complex.I • (show E from mfderiv IM 𝓘(ℝ,E) g x v)) :
    DifferentiableAt ℂ (g ∘ e.symm) (e x) := by
  let F := g ∘ e.symm
  have dF : MDifferentiableAt IM 𝓘(ℝ,E) F (e x) := hg.comp_of_eq _ hi (e.left_inv hx)
  have germ : F ∘ e =ᶠ[𝓝 x] g := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact congrArg g (e.left_inv hy)
  have transfer (v : M.model) :
      fderiv ℝ F (e x) (mfderiv IM IM e x v) = mfderiv IM 𝓘(ℝ,E) g x v := by
    have d := mfderiv_comp_apply x dF he v
    rw [germ.mfderiv_eq (I := IM) (I' := 𝓘(ℝ,E)), mfderiv_eq_fderiv] at d
    exact d.symm
  have surj : Function.Surjective (mfderiv IM IM e x) := by
    intro w
    refine ⟨mfderiv IM IM e.symm (e x) w, ?_⟩
    have h : e ∘ e.symm =ᶠ[𝓝 (e x)] id := e.symm.eventually_left_inverse (e.map_source hx)
    have d := mfderiv_comp_apply_of_eq (e x) he hi (e.left_inv hx) w
    rw [h.mfderiv_eq (I := IM) (I' := IM), mfderiv_id] at d
    exact d.symm
  apply differentiableAt_complex_of_real (mdifferentiableAt_iff_differentiableAt.mp dF)
  intro w
  obtain ⟨v,hv⟩ := surj w
  erw [← hv, ← le v, transfer, transfer, lg]

private theorem preferred_chart_deriv (x : N.carrier) (v : N.model) :
    mfderiv IN IN (chartAt N.model x) x v = v := by
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ _)]
  exact tangentCoordChange_self (I := IN) (v := v) (mem_extChartAt_source (I := IN) x)

/-- A map out of the new atlas is holomorphic at a point if its
original real differential takes `K` to multiplication by `I`. -/
theorem holomorphicAt_from (f : M.carrier → N.carrier) (x : M.carrier)
    (hf : MDifferentiableAt IM IN f x)
    (hol : ∀ v : M.model, mfderiv IM IN f x (K x v) =
      Complex.I • (show N.model from mfderiv IM IN f x v)) :
    MDifferentiableAt JM JN (show a.manifold.carrier → N.carrier from f)
      (show a.manifold.carrier from x) := by
  let c := chartAt N.model (f x)
  have dc := (mdifferentiable_chart (I := IN) (f x)).mdifferentiableAt (mem_chart_source _ _)
  have dx := (a.forward x x (a.mem x)).mdifferentiableAt (by simp)
  have di := (a.inverse x _ ((a.chart x).map_source (a.mem x))).mdifferentiableAt (by simp)
  have hg := holomorphic_coordinate (a.chart x) x (a.mem x) dx di (K x)
    (c ∘ f) (dc.comp x hf) (a.intertwine x x (a.mem x)) (by
      intro v
      unfold c
      erw [mfderiv_comp_apply x dc hf, mfderiv_comp_apply x dc hf,
        preferred_chart_deriv, preferred_chart_deriv, hol])
  rw [mdifferentiableAt_iff]
  exact ⟨hf.continuousAt, hg.differentiableWithinAt⟩

/-- A map into the new atlas is holomorphic at a point if its
original real differential takes multiplication by `I` to `K`. -/
theorem holomorphicAt_to (g : N.carrier → M.carrier) (x : N.carrier)
    (hg : MDifferentiableAt IN IM g x)
    (hol : ∀ v : N.model, mfderiv IN IM g x (Complex.I • v) =
      K (g x) (mfderiv IN IM g x v)) :
    MDifferentiableAt JN JM (show N.carrier → a.manifold.carrier from g) x := by
  have hx := mem_chart_source N.model x
  have dc := (mdifferentiable_chart (I := IN) x).mdifferentiableAt hx
  have di := (mdifferentiable_chart (I := IN) x).mdifferentiableAt_symm
    ((chartAt N.model x).map_source hx)
  have da := (a.forward (g x) (g x) (a.mem _)).mdifferentiableAt (by simp)
  have h := holomorphic_coordinate (M := N) (chartAt N.model x) x hx dc di
    (fun w => Complex.I • w) (a.chart (g x) ∘ g) (da.comp x hg)
    (by intro w; rw [preferred_chart_deriv, preferred_chart_deriv]) (by
      intro w
      erw [mfderiv_comp_apply x da hg, mfderiv_comp_apply x da hg, hol,
        a.intertwine (g x) (g x) (a.mem _)])
  rw [mdifferentiableAt_iff]
  exact ⟨hg.continuousAt, h.differentiableWithinAt⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.IntegrableAtlas
