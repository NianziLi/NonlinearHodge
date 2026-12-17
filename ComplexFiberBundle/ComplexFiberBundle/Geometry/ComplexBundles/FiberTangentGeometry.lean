import ComplexFiberBundle.Geometry.ComplexBundles.FiberCharts
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedDolbeaultLaw

/-! # The differential of the inclusion of a fiber -/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault

/-- In a model without boundary the preferred coordinate map at its own
center has identity derivative, directly by the local inverse law. -/
theorem preferredChart_derivative {𝕜 M T : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup T]
    [NormedSpace 𝕜 T] [TopologicalSpace M] [ChartedSpace T M] (x : M) :
    HasMFDerivAt 𝓘(𝕜,T) 𝓘(𝕜,T) (chartAt T x) x (ContinuousLinearMap.id 𝕜 T) := by
  refine ⟨(chartAt T x).continuousAt (mem_chart_source _ _), ?_⟩
  have hx := (chartAt T x).map_source (mem_chart_source T x)
  have h : (fun z => chartAt T x ((chartAt T x).symm z)) =ᶠ[𝓝 (chartAt T x x)] id := by
    filter_upwards [(chartAt T x).open_target.mem_nhds hx] with z hz
    exact (chartAt T x).right_inv hz
  have hd := (hasFDerivAt_id (𝕜 := 𝕜) (chartAt T x x)).congr_of_eventuallyEq h
  simpa [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, Function.comp_def] using! hd.hasFDerivWithinAt (s := Set.range (𝓘(𝕜,T)))

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι}
  (k : Atlas (E := E) (B := B) f U V) (s : S)

/-- Index of the preferred slice chart at the fiber point. -/
abbrev fiberIndex (x : Fiber f s) := (k.fiberChart_cover s x).choose
/-- The underlying point in the domain of the corresponding total chart. -/
abbrev fiberPoint (x : Fiber f s) : U.U (k.fiberIndex s x) :=
  ⟨x.val, (k.fiberChart_cover s x).choose_spec.1⟩

/-- The differential calculated in the actual sliced charted space on the fiber. -/
def fiberInclusionDeriv (x : Fiber f s) : V →L[ℂ] E :=
  letI := k.fiberChartedSpace s
  mfderiv 𝓘(ℂ,V) 𝓘(ℂ,E) (fun y : Fiber f s => y.val) x

/-- The inclusion of the fiber is holomorphic for the sliced charts. -/
theorem fiberInclusion_mdifferentiableAt (hinv : k.InverseHolomorphic) (x : Fiber f s) :
    letI := k.fiberChartedSpace s
    MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,E) (fun t : Fiber f s => t.val) x := by
  letI := k.fiberChartedSpace s
  let i := k.fiberIndex s x
  let y := k.fiberPoint s x
  let G := fun t : Fiber f s => (k.base i s, chartAt V x t)
  have hdG : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,B × V) G x :=
    (mdifferentiableAt_prod_module_iff _).2 ⟨mdifferentiableAt_const,
      (preferredChart_derivative x).mdifferentiableAt⟩
  have mem : x ∈ (Subtype.val ⁻¹' (U.U i : Set X) : Set (Fiber f s)) := y.property
  have hgerm : (fun t : Fiber f s => k.chart i t.val) =ᶠ[𝓝 x] G := by
    filter_upwards [((U.U i).isOpen.preimage continuous_subtype_val).mem_nhds mem] with t ht
    exact Prod.ext (k.chart_fiber_fst s i t ht) rfl
  have hi := hinv i y
  have eq : G x = k.chart i x.val := hgerm.eq_of_nhds.symm
  rw [← eq] at hi
  apply (hi.comp x hdG).congr_of_eventuallyEq
  filter_upwards [hgerm, ((U.U i).isOpen.preimage continuous_subtype_val).mem_nhds mem] with t ht ht'
  change t.val = (k.chart i).symm (G t)
  rw [← ht]
  exact ((k.chart i).left_inv ((k.source i).symm ▸ ht')).symm

/-- The inclusion of an actual fiber has derivative equal in adapted
coordinates to the injection into the second factor. -/
theorem fiberInclusionDeriv_coordinates (hinv : k.InverseHolomorphic) (x : Fiber f s) (w : V) :
    k.totalD (k.fiberIndex s x) (k.fiberPoint s x) (k.fiberInclusionDeriv s x w) = (0,w) := by
  letI := k.fiberChartedSpace s
  let i := k.fiberIndex s x
  let y := k.fiberPoint s x
  let ιf := fun t : Fiber f s => t.val
  let G := fun t : Fiber f s => (k.base i s, chartAt V x t)
  have hG : HasMFDerivAt 𝓘(ℂ,V) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) G x
      ((0 : V →L[ℂ] B).prod (ContinuousLinearMap.id ℂ V)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have h := (hasFDerivAt_prodMk_right (𝕜 := ℂ) (k.base i s) (chartAt V x x)).hasMFDerivAt
    exact h.comp x (preferredChart_derivative x)
  have hgerm : ((k.chart i) ∘ ιf) =ᶠ[𝓝 x] G := by
    have mem : x ∈ (Subtype.val ⁻¹' (U.U i : Set X) : Set (Fiber f s)) := y.property
    filter_upwards [((U.U i).isOpen.preimage continuous_subtype_val).mem_nhds mem] with t ht
    exact Prod.ext (k.chart_fiber_fst s i t ht) rfl
  have hincl := k.fiberInclusion_mdifferentiableAt s hinv x
  have hcomp := (k.total_derivative i y).comp x hincl.hasMFDerivAt
  have eq := hcomp.mfderiv.symm.trans (hgerm.mfderiv_eq.trans hG.mfderiv)
  exact DFunLike.congr_fun eq w

local notation "Vert" => TangentSequence.Vertical (E := E) (B := B) f

/-- The actual differential of the inclusion identifies the tangent space
of the sliced fiber with the vertical tangent of the original fibration. -/
def fiberTangentEquiv (hinv : k.InverseHolomorphic) (x : Fiber f s) :
    (letI := k.fiberChartedSpace s; TangentSpace 𝓘(ℂ,V) x) ≃L[ℂ] Vert x.val := by
  let i := k.fiberIndex s x
  let y := k.fiberPoint s x
  let J := k.totalD i y
  let D := k.fiberInclusionDeriv s x
  have hcoord : ∀ w, J (D w) = (0,w) := k.fiberInclusionDeriv_coordinates s hinv x
  have hker : ∀ w, D w ∈ Vert x.val := by
    intro w
    apply (k.baseD i y).injective
    erw [map_zero, ← k.base_block i y]
    exact congrArg Prod.fst (hcoord w)
  let L := D.codRestrict (Vert x.val) hker
  let R := (ContinuousLinearMap.snd ℂ B V).comp
    (J.toContinuousLinearMap.comp (Vert x.val).subtypeL)
  refine ContinuousLinearEquiv.equivOfInverse L R ?_ ?_
  · intro w
    exact congrArg Prod.snd (hcoord w)
  · intro v
    apply Subtype.ext
    apply J.injective
    change J (D (J v.val).2) = J v.val
    rw [hcoord]
    refine Prod.ext ?_ rfl
    change 0 = (k.totalD i y v.val).1
    erw [k.base_block i y, v.property, map_zero]

/-- Composing the equivalence with the inclusion of the kernel recovers
the differential of the geometric fiber inclusion. -/
@[simp] theorem fiberTangentEquiv_val (hinv : k.InverseHolomorphic) (x : Fiber f s) (v : V) :
    (k.fiberTangentEquiv s hinv x v).val = k.fiberInclusionDeriv s x v := rfl

theorem range_fiberInclusionDeriv (hinv : k.InverseHolomorphic) (x : Fiber f s) :
    LinearMap.range (k.fiberInclusionDeriv s x).toLinearMap = Vert x.val := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact (k.fiberTangentEquiv s hinv x w).property
  · intro h
    let t : Vert x.val := ⟨z, h⟩
    refine ⟨(k.fiberTangentEquiv s hinv x).symm t, ?_⟩
    exact congrArg Subtype.val ((k.fiberTangentEquiv s hinv x).apply_symm_apply t)

/-- In any adapted chart containing the fiber point, the derivative of
the slice coordinates is the vertical component of the total chart
Jacobian applied to the differential of the inclusion. -/
theorem fiberChart_derivative (hinv : k.InverseHolomorphic) (x anchor : Fiber f s)
    (i : ι) (hs : s ∈ (k.base i).source) (hx : x.val ∈ U.U i) :
    letI := k.fiberChartedSpace s
    HasMFDerivAt 𝓘(ℂ,V) 𝓘(ℂ,V) (k.fiberChart s i anchor hs) x
      ((ContinuousLinearMap.snd ℂ B V).comp
        ((k.totalD i ⟨x.val, hx⟩).toContinuousLinearMap.comp (k.fiberInclusionDeriv s x))) := by
  letI := k.fiberChartedSpace s
  let inc := fun t : Fiber f s => t.val
  have hc := (hasMFDerivAt_snd (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,V)) (k.chart i x.val)).comp
    (I := 𝓘(ℂ,E)) (f := k.chart i) x.val (k.total_derivative i ⟨x.val, hx⟩)
  exact hc.comp (I := 𝓘(ℂ,V)) (f := inc) x
    (k.fiberInclusion_mdifferentiableAt s hinv x).hasMFDerivAt

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
