import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorFromBundle
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorConnection

/-!
# Comparison with the original total space

The kernel defining the vertical tangent and the differential of an
arbitrary section agree with the corresponding derivatives in the core
atlas, before taking any covariant derivatives.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Native

set_option maxHeartbeats 650000

universe u
variable (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (E : S → Type*) [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)]
  [∀ s, Module ℝ (E s)] [∀ s, TopologicalSpace (E s)]
  [TopologicalSpace (TotalSpace V E)] [FiberBundle V E]
  [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,B)]

local instance nativeCharts : ChartedSpace (B × V) (TotalSpace V E) :=
  inferInstanceAs (ChartedSpace (ModelProd B V) (TotalSpace V E))

omit [∀ s, AddCommGroup (E s)] [NormedSpace ℝ B] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [∀ s, Module ℂ (E s)] [∀ s, Module ℝ (E s)]
  [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,B)] in
private theorem chart_eq (x t : TotalSpace V E) :
    chartAt (B × V) x t =
      (chartAt B x.proj (trivializationAt V E x.proj t).1,(trivializationAt V E x.proj t).2) := by
  change chartAt (ModelProd B V) x t = _
  rw [FiberBundle.chartedSpace_chartAt]
  rfl

/-- The projection of the given bundle in its total manifold charts. -/
def projection (x : TotalSpace V E) : (B × V) →L[ℝ] B :=
  mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B) (π V E) x

theorem projection_eq (x : TotalSpace V E) :
    projection B V E x = (atlas B V E).dProj x.proj
      (VectorBundle.continuousLinearEquivAt ℂ V E x.proj x.2) := by
  rw [Atlas.dProj_eq]
  have hs : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ (π V E) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_proj E
  let e := chartAt (B × V) x
  let d := chartAt B x.proj
  have hx : x ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hx
  have h : d ∘ (π V E) ∘ e.symm =ᶠ[𝓝 (e x)]
      (ContinuousLinearMap.fst ℝ B V : (B × V) → B) := by
    filter_upwards [e.open_target.eventually_mem ht] with y hy
    have hl := (chart_eq B V E x (e.symm y)).symm.trans (e.right_inv hy)
    have hz := (trivializationAt V E x.proj).coe_fst' (x := e.symm y)
      ((trivializationAt V E x.proj).mem_source.mp (e.map_target hy).1)
    change chartAt B x.proj (e.symm y).proj = y.1
    exact (congrArg (chartAt B x.proj) hz.symm).trans (congrArg Prod.fst hl)
  unfold projection mfderiv
  rw [ite_eq_left ((hs x).mdifferentiableAt (by simp))]
  change fderivWithin ℝ (d ∘ (π V E) ∘ e.symm) (Set.range (id : B × V → B × V)) (e x) = _
  rw [Set.range_id,fderivWithin_univ,h.fderiv_eq,(ContinuousLinearMap.fst ℝ B V).hasFDerivAt.fderiv]

/-- The actual section derivative in its original total space. -/
def sectionD (u : ∀ s, E s) (s : S) : B →L[ℝ] B × V :=
  mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) (fun t => TotalSpace.mk' V t (u t)) s

theorem sectionD_eq (u : ∀ s, E s)
    (hu : ContMDiff 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V)) ∞ (fun t => TotalSpace.mk' V t (u t)))
    (s : S) :
    sectionD B V E u s = (show B →L[ℝ] B × V from
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) ((atlas B V E).graph (components V E u)) s) := by
  have hu' := (smooth_iff B V E u).mpr hu
  refine Eq.trans ?_ (Atlas.graph_derivative hu' s).symm
  let U := fun t => TotalSpace.mk' V t (u t)
  let c := chartAt (B × V) (U s)
  let e := chartAt B s
  have hs : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ U := by
    rw [modelWithCornersSelf_prod]
    exact hu
  have hx : s ∈ e.source := mem_chart_source _ _
  have he : e.symm (e s) ∈ (trivializationAt V E s).baseSet := by
    rw [e.left_inv hx]
    exact FiberBundle.mem_baseSet_trivializationAt V E s
  have h : c ∘ U ∘ e.symm =ᶠ[𝓝 (e s)]
      fun z => (z,(atlas B V E).localValue (components V E u) s s z) := by
    filter_upwards [e.open_target.eventually_mem (e.map_source hx),
      (e.symm.continuousAt (e.map_source hx)).eventually
        ((trivializationAt V E s).open_baseSet.eventually_mem he)] with z hz ht
    let t := e.symm z
    have K := (trivializationAt V E s).coe_fst' (x := U t) ht
    change chartAt (B × V) (U s) (U t) = _
    rw [chart_eq]
    apply Prod.ext
    · exact (congrArg e K).trans (e.right_inv hz)
    · change (trivializationAt V E s (U t)).2 =
        (trivializationAt V E t).coordChangeL ℂ (trivializationAt V E s) t
          ((trivializationAt V E t).linearEquivAt ℂ t
            (FiberBundle.mem_baseSet_trivializationAt V E t) (u t))
      rw [Trivialization.coe_coordChangeL _ _
        ⟨FiberBundle.mem_baseSet_trivializationAt V E t,ht⟩,
        LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
      rfl
  unfold sectionD mfderiv
  rw [ite_eq_left ((hs s).mdifferentiableAt (by simp))]
  change fderivWithin ℝ (c ∘ U ∘ e.symm) (Set.range (id : B → B)) (e s) = _
  rw [Set.range_id,fderivWithin_univ,h.fderiv_eq]
  rfl

end Native
end NonlinearBKNMorphism.ClassicalBundles.Vector
