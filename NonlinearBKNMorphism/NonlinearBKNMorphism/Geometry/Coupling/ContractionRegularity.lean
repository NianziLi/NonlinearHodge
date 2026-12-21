import NonlinearBKNMorphism.Geometry.Coupling.SliceComoment
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

/-!
# Smooth contraction in relative coordinates

The pullback of a smooth form contracted against a smooth field can
be differentiated as a family of continuous linear maps. No ambient
trivialization of the tangent bundle is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bundle Bochner MetricTensor Graphs.Hamiltonian Set Filter
open scoped Manifold ContDiff Topology

variable {E A X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℝ,A) ∞ X]

def pairMap : TwoForm A →L[ℝ] A →L[ℝ] A →L[ℝ] ℝ := by
  let f : TwoForm A →ₗ[ℝ] A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
    { toFun := bilinear
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro a b h
    exact two_ext fun v w => congrArg (fun m => m v w) h
  let _ : FiniteDimensional ℝ (TwoForm A) :=
    FiniteDimensional.of_injective (V₂ := A →ₗ[ℝ] A →ₗ[ℝ] ℝ) f hi
  let g : TwoForm A →ₗ[ℝ] A →L[ℝ] A →L[ℝ] ℝ :=
    { toFun := fun a =>
        (LinearMap.toContinuousLinearMap.toLinearMap.comp (f a)).toContinuousLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) («E» := TwoForm A)
    (F' := A →L[ℝ] A →L[ℝ] ℝ) g

variable {p : E → X} {U : Set E} {W : Subfibrations.TwoForm A X}
    (hw : Subfibrations.SmoothTwo W)
    (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,A) ∞ p U)
    {ξ : (x : X) → TangentSpace 𝓘(ℝ,A) x}
    (hξ : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y, ξ y⟩ : TangentBundle 𝓘(ℝ,A) X)) (p z))

include hw ho hp hξ in
theorem smooth_contraction_plot :
    ContDiffOn ℝ ∞ (fun z => (pairMap (val W (p z)) (ξ (p z))).comp (D E A p z)) U := by
  intro z hz
  let c := chartAt A (p z)
  have hc : p z ∈ c.source := mem_chart_source _ _
  have cf : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c c.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm c.target := contMDiffOn_chart_symm
  have h₁ := hp.contMDiffAt (ho.mem_nhds hz)
  have h₂ := cf.contMDiffAt (c.open_source.mem_nhds hc)
  have ha : ContDiffAt ℝ ∞ (c ∘ p) z := (h₂.comp z h₁).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun u => D A A c (p u) (ξ (p u))) z := by
    have ht := h₂.contMDiffAt_tangentMap (X := ⟨p z,ξ (p z)⟩) (m := ∞) (by simp)
    have hr := (ht.comp (f := fun y => (⟨y, ξ y⟩ : TangentBundle 𝓘(ℝ,A) X))
      (p z) (hξ z hz)).comp z h₁
    apply contMDiffAt_iff_contDiffAt.mp
    simpa only [trivializationAt_model_space_apply] using!
      (contMDiffAt_totalSpace_iff.mp hr).2
  have hw' := (regularity_plot hw c.open_target ci).1.contDiffAt
    (c.open_target.mem_nhds (c.map_source hc))
  have hd := ((pairMap.contDiff.contDiffAt.comp z (hw'.comp z ha)).clm_apply hv).clm_comp
    (ha.fderiv_right (m := ∞) (by simp))
  apply ContDiffAt.contDiffWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hz,
    h₁.continuousAt.eventually (c.open_source.eventually_mem hc)] with y hy hy'
  have d := mfderiv_comp y
    ((cf.contMDiffAt (c.open_source.mem_nhds hy')).mdifferentiableAt (by simp))
    ((hp.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at d
  have iv (v : A) : D A A c.symm (c (p y)) (D A A c (p y) v) = v :=
    chartInverse_forward c cf ci (p y) hy' v
  ext v
  change val W (p y) ![ξ (p y),D E A p y v] =
    plot W c.symm (c (p y)) ![D A A c (p y) (ξ (p y)), fderiv ℝ (c ∘ p) y v]
  have dv : fderiv ℝ (c ∘ p) y v = D A A c (p y) (D E A p y v) :=
    DFunLike.congr_fun d v
  rw [dv, plot_eval]
  change _ = val W (c.symm (c (p y))) ![D A A c.symm (c (p y)) (D A A c (p y) (ξ (p y))),
    D A A c.symm (c (p y)) (D A A c (p y) (D E A p y v))]
  erw [iv (ξ (p y)), iv (D E A p y v),c.left_inv hy']

end NonlinearBKNMorphism.Coupling.Global

