import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import NonlinearBKNMorphism.Geometry.Correspondence.BundleContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# From smooth two-forms on plots to the degree integrands

The minimal coupling calculation uses alternating maps on plots.
Regularity of the metric degree uses the evaluation map on the Whitney
sum of two copies of the tangent bundle. Here we pass from the first
description to the second using a smooth parametrization near each point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open scoped Manifold Topology ContDiff
open Bundle Filter Coupling Coupling.Global

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) 1 X]

omit [FiniteDimensional ℝ E] in
private theorem continuous_pair :
    Continuous (fun p : Coupling.TwoForm E × (Fin 2 → E) => p.1 p.2) := by
  let f : Coupling.TwoForm E × (Fin 2 → E) → Coupling.TwoForm E := Prod.fst
  let g (j : Fin 2) (p : Coupling.TwoForm E × (Fin 2 → E)) := p.2 j
  have h : Differentiable ℝ f := differentiable_fst
  exact (h.continuousAlternatingMap_apply (g := g) (fun j =>
    (ContinuousLinearMap.proj j : (Fin 2 → E) →L[ℝ] E).differentiable.comp differentiable_snd)).continuous

/-- The map to continuous alternating forms is taken in a local chart.
The underlying model need not carry a global frame of tangent vectors. -/
theorem continuousForm_of_plots {Ω : Subfibrations.TwoForm E X}
    (hΩ : Subfibrations.SmoothTwo Ω)
    (charts : ∀ x : X, ∃ c : OpenPartialHomeomorph X E, x ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 c c.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target) :
    ContinuousForm E (M := X) (fun x => Hamiltonian.bilinear (T := E) (Global.val (A := E) Ω x)) := by
  let T := fun x : X => TangentSpace 𝓘(ℝ,E) x
  let R := TotalSpace (E × E) (T ×ᵇ T)
  have diag := (FiberBundle.Prod.isInducing_diag E T E T).continuous
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨c,hq,cf,ci⟩ := charts q.1
  let x (t : R) := t.1
  have hx : ContinuousAt x q := (FiberBundle.continuous_proj (E × E) (T ×ᵇ T)).continuousAt
  have cf' := cf.contMDiffAt (c.open_source.mem_nhds hq)
  have vel (a : (t : R) → T (x t))
      (ha : ContinuousAt (fun t => (⟨x t,a t⟩ : TangentBundle 𝓘(ℝ,E) X)) q) :
      ContinuousAt (fun t => D E E c (x t) (a t)) q := by
    have h := (cf'.continuousAt_tangentMap (x₀ := ⟨x q, a q⟩) le_rfl).comp
      (f := fun t => (⟨x t, a t⟩ : TangentBundle 𝓘(ℝ,E) X)) ha
    have k := (FiberBundle.continuousAt_totalSpace E _).mp h
    simpa only [trivializationAt_model_space_apply] using! k.2
  let z (t : R) := ![D E E c t.1 t.2.1, D E E c t.1 t.2.2]
  have hz : ContinuousAt z q := by
    rw [continuousAt_pi]
    intro j
    fin_cases j
    · exact vel (fun t => t.2.1) diag.fst.continuousAt
    · exact vel (fun t => t.2.2) diag.snd.continuousAt
  have hv := (regularity_plot hΩ c.open_target ci).1.continuousOn.continuousAt
    (c.open_target.mem_nhds (c.map_source hq))
  have ht : ContinuousAt (fun t : R => (plot Ω c.symm (c (x t)),z t)) q :=
    (hv.comp (f := fun t => c (x t)) (cf'.continuousAt.comp hx)).prodMk hz
  apply (continuous_pair.continuousAt.comp ht).congr_of_eventuallyEq
  filter_upwards [hx.preimage_mem_nhds (c.open_source.mem_nhds hq)] with t ht
  have iv (v : E) : D E E c.symm (c t.1) (D E E c t.1 v) = v := by
    have he : c.symm ∘ c =ᶠ[𝓝 t.1] id :=
      (c.open_source.eventually_mem ht).mono fun _ hy => c.left_inv hy
    have e := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp t.1 ((ci.contMDiffAt
      (c.open_target.mem_nhds (c.map_source ht))).mdifferentiableAt (by simp))
      ((cf.contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero),
      mfderiv_id] at e
    exact DFunLike.congr_fun e v
  change _ = plot Ω c.symm (c t.1) ![D E E c t.1 t.2.1, D E E c t.1 t.2.2]
  rw [plot_eval, c.left_inv ht]
  exact congrArg (fun u : Fin 2 → E => Global.val (A := E) Ω t.1 u)
    (congrArg₂ (fun a b : E => ![a,b]) (iv t.2.1).symm (iv t.2.2).symm)

theorem continuousForm_of_smooth [IsManifold 𝓘(ℝ,E) ∞ X]
    {Ω : Subfibrations.TwoForm E X} (hΩ : Subfibrations.SmoothTwo Ω) :
    ContinuousForm E (M := X) (fun x => Hamiltonian.bilinear (T := E) (Global.val (A := E) Ω x)) :=
  continuousForm_of_plots hΩ fun x => ⟨chartAt E x, mem_chart_source _ _,
    contMDiffOn_chart, contMDiffOn_chart_symm⟩


variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

/-- The given complex atlas also gives a smooth real atlas. -/
theorem realBaseSmooth (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] (S : Type*)
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S] :
    IsManifold 𝓘(ℝ,B) ∞ S := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,B)) he he').1
  have o : IsOpen (𝓘(ℂ,B).symm ⁻¹' (e.symm.trans e').source ∩ Set.range 𝓘(ℂ,B)) := by
    simpa using (e.symm.trans e').open_source
  let _ := FiniteDimensional.completeSpace ℂ B
  have a := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
    o (h.differentiableOn one_ne_zero)
  exact ContDiffOn.restrict_scalars ℝ (a.contDiffOn o.uniqueDiffOn)

/-- The sum of the two corrections is continuous in the real tangent bundle. -/
theorem continuousBaseSum [FiniteDimensional ℝ B]
    {ζ ζ' : Subfibrations.TwoForm B S} (h : Subfibrations.SmoothTwo ζ)
    (h' : Subfibrations.SmoothTwo ζ') :
    ContinuousBaseForm B (S := S)
      (fun s => Hamiltonian.bilinear (Global.val ζ s) + Hamiltonian.bilinear (Global.val ζ' s)) := by
  let _ := realBaseSmooth B S
  have a := continuousForm_of_smooth h
  have d := continuousForm_of_smooth h'
  unfold ContinuousForm at a d
  exact a.add d

omit [FiniteDimensional ℝ E] in
theorem Hamiltonian.bilinear_isAlt (Ω : TwoForm E) :
    (Hamiltonian.bilinear Ω).IsAlt := by
  intro v
  change Ω ![v,v] = 0
  have h := swap_two Ω v v
  linarith

end NonlinearBKNMorphism.Graphs
