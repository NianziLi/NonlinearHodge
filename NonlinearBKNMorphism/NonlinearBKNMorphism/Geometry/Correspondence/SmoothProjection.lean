import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Horizontal projection of smooth two-forms

The splitting of an Ehresmann connection is smooth as a projector on
the tangent bundle. Applying its complement to the tangent vectors
of a plot and writing the result in a chart gives smooth coefficients.
Thus the horizontal block of a smooth extension is smooth.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bundle Filter Set Sections Subfibrations
open scoped Manifold ContDiff Topology

universe u

variable {B V : Type u} {C : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  {X S : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} (H : RealConnection B V f)

private theorem tangent_section (a t : C) :
    ContMDiffAt 𝓘(ℝ,C) (𝓘(ℝ,C).prod 𝓘(ℝ,C)) ∞
      (fun z : C => (⟨z,a⟩ : TangentBundle 𝓘(ℝ,C) C)) t := by
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
  simp only [trivializationAt_model_space_apply]
  exact contMDiffAt_const

private theorem chart_velocity {p : C → X} {t : C} {q : X → B × V}
    (hq : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q (p t))
    (v : C → B × V)
    (hv : ContMDiffAt 𝓘(ℝ,C) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun z => (⟨p z,v z⟩ : TangentBundle 𝓘(ℝ,B × V) X)) t) :
    ContDiffAt ℝ ∞ (fun z => D (B × V) (B × V) q (p z) (v z)) t := by
  have h := (hq.contMDiffAt_tangentMap (X := ⟨p t,v t⟩) (m := ∞) (by simp)).comp t hv
  apply contMDiffAt_iff_contDiffAt.mp
  simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_totalSpace_iff.mp h).2

/-- The horizontal projection of a parameter velocity, written in
arbitrary smooth coordinates. -/
theorem chart_horizontal {p : C → X} {t : C} {q : X → B × V}
    (hp : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,B × V) ∞ p t)
    (hq : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q (p t))
    (a : C) :
    ContDiffAt ℝ ∞ (fun z => D (B × V) (B × V) q (p z)
      (H.lift (p z) (D (B × V) B f (p z) (D C (B × V) p z a)))) t := by
  let v (z : C) := D C (B × V) p z a
  let w (z : C) : B × V := H.lift (p z) (D (B × V) B f (p z) (v z))
  have h := (hp.contMDiffAt_tangentMap (X := ⟨t,a⟩) (m := ∞) (by simp)).comp t
    (tangent_section a t)
  have h₁ := chart_velocity hq v h
  have h₂ := chart_velocity hq (fun z => v z - w z) ((H.smooth _).comp t h)
  apply (h₁.sub h₂).congr_of_eventuallyEq
  filter_upwards with z
  change _ = D (B × V) (B × V) q (p z) (v z) - D (B × V) (B × V) q (p z) (v z - w z)
  rw [map_sub, sub_sub_cancel]

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

/-- Smoothness of the horizontal block follows from smoothness of
the connection and of the original two-form. -/
theorem smooth_block {Ω : Subfibrations.TwoForm (B × V) X} (hΩ : SmoothTwo Ω) :
    SmoothTwo (total (B × V) f (block Ω (fun x =>
      LinearMap.toContinuousLinearMap (H.lift x)))) := by
  intro n p U ho hp t ht
  let R := Fin n → ℝ
  let c := chartAt (B × V) (p t)
  have hc : p t ∈ c.source := mem_chart_source _ _
  have cf : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target := contMDiffOn_chart_symm
  have cg := cf.contMDiffAt (c.open_source.mem_nhds hc)
  have hg := hp.contMDiffAt (ho.mem_nhds ht)
  let L : X → B →L[ℝ] (B × V) := fun x => LinearMap.toContinuousLinearMap (H.lift x)
  let K : R → R →L[ℝ] (B × V) := fun z =>
    (D (B × V) (B × V) c (p z)).comp ((L (p z)).comp ((D (B × V) B f (p z)).comp (D R (B × V) p z)))
  have hk : ContDiffAt ℝ ∞ K t := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro a
    exact (chart_horizontal H hg cg a).contDiffWithinAt
  have hn := (regularity_plot hΩ c.open_target ci).1.contDiffAt
    (c.open_target.mem_nhds (c.map_source hc))
  have hv := hn.comp t (contMDiffAt_iff_contDiffAt.mp (cg.comp t hg))
  have hK := (contMDiffAt_iff_contDiffAt.mpr hk).compContinuousLinearMapCLM
    (ι := Fin 2) (F₃ := ℝ)
  apply ContDiffAt.contDiffWithinAt
  apply ((contMDiffAt_iff_contDiffAt.mp hK).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc)] with z hz
  have iv (v : B × V) : D (B × V) (B × V) c.symm (c (p z)) (D (B × V) (B × V) c (p z) v) = v := by
    have he : c.symm ∘ c =ᶠ[𝓝 (p z)] id :=
      (c.open_source.eventually_mem hz).mono fun _ hy => c.left_inv hy
    have e := he.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
    rw [mfderiv_comp (p z) ((ci.contMDiffAt
      (c.open_target.mem_nhds (c.map_source hz))).mdifferentiableAt (by simp))
      ((cf.contMDiffAt (c.open_source.mem_nhds hz)).mdifferentiableAt (by simp)),
      mfderiv_id] at e
    exact DFunLike.congr_fun e v
  change plot (total (B × V) f (block Ω L)) p z =
    (plot Ω c.symm (c (p z))).compContinuousLinearMap (K z)
  apply two_ext
  intro a b
  rw [eval_comp, plot_eval, plot_eval, c.left_inv hz]
  change ((val Ω (p z)).compContinuousLinearMap (L (p z))).compContinuousLinearMap
    (D (B × V) B f (p z)) ![D R (B × V) p z a,D R (B × V) p z b] = _
  rw [eval_comp, eval_comp]
  simp only [K, ContinuousLinearMap.comp_apply, iv]

end NonlinearBKNMorphism.Coupling.Global
