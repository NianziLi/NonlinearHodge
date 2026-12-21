import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-!
# Velocities of curves in an embedded manifold

The ambient derivative of a curve determines a tangent vector of the
source even when no regularity of the lifted curve is assumed. The
embedding gives continuity of the lift at the point. A smooth local
left inverse of the immersion then gives differentiability.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Filter Global
open scoped Manifold Topology ContDiff

variable {E V Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Y] [ChartedSpace E Y]
    {f : Y → V} {x : Y} {v : V}

/-- Every vector in the range is realized by a straight line in the
source chart. No embedding or finite-dimensional hypothesis is needed. -/
theorem exists_curve_of_deriv (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) f x) (a : E) :
    ∃ c : ℝ → Y, c 0 = x ∧ HasDerivAt (fun t => f (c t)) (D E V f x a) 0 := by
  let e := chartAt E x
  let F := f ∘ e.symm
  have hd : DifferentiableWithinAt ℝ F (Set.range (id : E → E)) (e x) :=
    hf.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id,differentiableWithinAt_univ] at hd
  have he : fderiv ℝ F (e x) = D E V f x := by
    unfold D mfderiv
    rw [ite_eq_left hf]
    change _ = fderivWithin ℝ F (Set.range (id : E → E)) (e x)
    rw [Set.range_id,fderivWithin_univ]
  let ℓ : ℝ → E := fun t => e x + t • a
  have h₀ : ℓ 0 = e x := by simp [ℓ]
  have hℓ : HasDerivAt ℓ a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add (e x)
  refine ⟨e.symm ∘ ℓ, ?_,?_⟩
  · rw [Function.comp_apply,h₀,e.left_inv (mem_chart_source _ _)]
  · have d : HasFDerivAt F (D E V f x) (ℓ 0) := by
      rw [h₀,← he]
      exact hd.hasFDerivAt
    exact d.comp_hasDerivAt 0 hℓ

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [IsManifold 𝓘(ℝ,E) ∞ Y]

/-- A curve with differentiable image under a smooth embedding is
differentiable at the corresponding point of the source. -/
theorem curve_mdifferentiableAt (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ f x)
    (hi : Function.Injective (D E V f x)) (he : Topology.IsEmbedding f)
    {c : ℝ → Y} (hc : c 0 = x) (hd : HasDerivAt (fun t => f (c t)) v 0) :
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 := by
  subst x
  obtain ⟨g,hg,hgf⟩ := Graphs.Immersed.leftInverse hf hi
  have hcont : ContinuousAt c 0 := he.isInducing.continuousAt_iff.mpr hd.continuousAt
  have d : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) (f ∘ c) 0 := hd.differentiableAt.mdifferentiableAt
  apply ((hg.mdifferentiableAt (by simp)).comp 0 d).congr_of_eventuallyEq
  exact (hgf.comp_tendsto hcont).symm

/-- The velocities in the ambient vector space are precisely the
image of the manifold differential. -/
theorem exists_curve_iff_mem_range (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ f x)
    (hi : Function.Injective (D E V f x)) (he : Topology.IsEmbedding f) :
    (∃ c : ℝ → Y, c 0 = x ∧ HasDerivAt (fun t => f (c t)) v 0) ↔
      ∃ a : E, D E V f x a = v := by
  constructor
  · rintro ⟨c,hc,hd⟩
    subst x
    have d := curve_mdifferentiableAt hf hi he rfl hd
    refine ⟨D ℝ E c 0 1,?_⟩
    have h := mfderiv_comp (0 : ℝ) (hf.mdifferentiableAt (by simp)) d
    rw [mfderiv_eq_fderiv] at h
    have hv : fderiv ℝ (f ∘ c) 0 = ContinuousLinearMap.toSpanSingleton ℝ v :=
      hd.hasFDerivAt.fderiv
    rw [hv] at h
    exact (DFunLike.congr_fun h.symm 1).trans (one_smul ℝ v)
  · rintro ⟨a,rfl⟩
    exact exists_curve_of_deriv (hf.mdifferentiableAt (by simp)) a

end NonlinearBKNMorphism.Coupling.Associated
