import NonlinearBKNMorphism.Geometry.Linearization.BottAdapted

/-!
# The real Bott connection along a horizontal section

Under the splitting of the normal quotient, the restriction of the Bott
partial connection to a horizontal section is the pullback derivative.
Only local flatness near the section is needed for vanishing curvature.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 1000000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)

open private formula from NonlinearBKNMorphism.Geometry.Linearization.RealLaws

variable (u : SmoothSection B V f) (H : RealConnection B V f)
    {s : S} {σ : ∀ t, verticalSpace B V f (u.map t)}
    {Z W : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}

namespace Patch

variable (C : Patch B V f)

omit [FiniteDimensional ℝ V] in
theorem normal_components (hs : u.map s ∈ C.c.source)
    (hw : ∀ᶠ t in 𝓝 s, normalEquiv H (u.map t) (normalClass H (u.map t) (W (u.map t))) = σ t) :
    C.components u σ =ᶠ[𝓝 (C.d s)]
      Bott.normal (localLift H C.coords) (C.coordField W) ∘
        (fun t => (t,localSection u C.coords t)) := by
  have hi := C.in_base u hs
  have he : ∀ᶠ t in 𝓝 (C.d.symm (C.d s)),
      normalEquiv H (u.map t) (normalClass H (u.map t) (W (u.map t))) = σ t := by
    rwa [C.d.left_inv hi]
  filter_upwards [C.graph_near u hs,(C.d.continuousAt_symm (C.d.map_source hi)).eventually he]
    with t ht ht'
  obtain ⟨hm,hd⟩ := ht
  have h := C.normal_read H hm W
  rw [ht',← C.point u hm,hd] at h
  exact h

omit [FiniteDimensional ℝ V] in
theorem normal_components_diff (hs : u.map s ∈ C.c.source) (hf : IsFlat u H)
    (hW : RegularFieldAt W (u.map s))
    (hw : ∀ᶠ t in 𝓝 s, normalEquiv H (u.map t) (normalClass H (u.map t) (W (u.map t))) = σ t) :
    let Γ := localLift H C.coords
    let A := Bott.normal Γ (C.coordField W)
    let p := C.c (u.map s)
    C.components u σ (C.d s) = A p ∧
      ∀ b : B, fderiv ℝ (C.components u σ) (C.d s) b = fderiv ℝ A p (b,Γ p b) := by
  let Γ := localLift H C.coords
  let A := Bott.normal Γ (C.coordField W)
  let φ (t : B) := (t,localSection u C.coords t)
  have he : φ (C.d s) = C.c (u.map s) := C.point u hs
  have hd : DifferentiableAt ℝ A (φ (C.d s)) := by
    rw [he]
    exact Bott.normal_diff ((C.smooth_lift H (C.c.map_source hs)).differentiableAt (by simp))
      ((C.coordField_smooth hs hW).differentiableAt (by simp))
  have h := C.normal_components u H hs hw
  have d := (hasFDerivAt_id (C.d s)).prodMk
    ((smooth_localSection (C.chart u hs)).differentiableAt two_ne_zero).hasFDerivAt
  have e := h.fderiv_eq.trans (hd.hasFDerivAt.comp (C.d s) d).fderiv
  refine ⟨h.eq_of_nhds.trans (congrArg A he),?_⟩
  intro b
  refine (DFunLike.congr_fun e b).trans ?_
  change fderiv ℝ A (φ (C.d s)) (b,fderiv ℝ (localSection u C.coords) (C.d s) b) = _
  rw [he,local_horizontal hf (C.chart u hs),C.point u hs]

end Patch

/-- Remark 2.39. A representative of the normal section may have a
horizontal component. The derivative does not depend on it. -/
theorem bott_restriction (hf : IsFlat u H) (hH : FlatAt H (u.map s))
    (hZ : RegularFieldAt Z (u.map s)) (hW : RegularFieldAt W (u.map s))
    (hz : ∀ᶠ x in 𝓝 (u.map s), normalClass H x (Z x) = 0)
    {v : B} (hv : Z (u.map s) = H.lift (u.map s) v)
    (hw : ∀ᶠ t in 𝓝 s, normalEquiv H (u.map t) (normalClass H (u.map t) (W (u.map t))) = σ t) :
    normalEquiv H (u.map s) (bottClass H Z W (u.map s)) = derivative u H σ s v := by
  let C := (realCore u H).indexAt s
  have hs : u.map s ∈ C.c.source := (realCore u H).mem_baseSet_at s
  have d : C.frame H hs (derivative u H σ s v) = C.localDerivative u H σ s v :=
    (C.frame H hs).apply_symm_apply _
  have a := C.normal_components_diff u H hs hf hW hw
  have e : C.coordField Z (C.c (u.map s)) =
      (C.velocity s v,localLift H C.coords (C.c (u.map s)) (C.velocity s v)) := by
    rw [C.coordField_at hs,hv,C.axis H hs,u.right]
  apply (C.frame H hs).injective
  rw [C.bott_read H hs hH hZ hW hz,d,formula u H σ C hs v,e,a.1,a.2]

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
private theorem constant_curvature {Γ : E → B →L[ℝ] V} {p : E}
    (hΓ : DifferentiableAt ℝ Γ p)
    (hf : ∀ a b : B, lieBracket ℝ (fun z => (a,Γ z a)) (fun z => (b,Γ z b)) p = 0)
    (a b : B) :
    curvature Γ (fun _ => a) (fun _ => b) p = 0 := by
  have d (c : B) (w : E) : fderiv ℝ (lift Γ (fun _ => c)) p w = fderiv ℝ Γ p w c := by
    unfold lift
    rw [fderiv_clm_apply hΓ (differentiableAt_const c)]
    simp
  have h := Bott.flat_axes hΓ hf a b
  rw [curvature,d,d]
  simp only [lieBracket,fderiv_const_apply,zero_apply,sub_zero,lift,map_zero]
  exact sub_eq_zero.mpr h

/-- Flatness is required only on a neighborhood of the section, even
for the conclusion about the curvature of the pullback connection. -/
theorem bott_flat (hf : IsFlat u H) (hH : FlatNear H u)
    (C : Patch B V f) (hs : u.map s ∈ C.c.source)
    {v w : B → B} {A : B → V}
    (hv : ContDiffAt ℝ 2 v (C.d s)) (hw : ContDiffAt ℝ 2 w (C.d s))
    (hA : ContDiffAt ℝ 2 A (C.d s)) :
    ∀ L, pullbackCurvature (localLift H C.coords) (localSection u C.coords) L v w A (C.d s) = 0 := by
  let r := localSection u C.coords (C.d s)
  have ht : (C.d s,r) ∈ C.c.target := by
    rw [show (C.d s,r) = C.c (u.map s) from C.point u hs]
    exact C.c.map_source hs
  have h := flat_section_linearization hf (C.chart_near u hs)
    ((C.smooth_lift H ht).of_le (by simp)) hv hw hA
  apply h.2.2.2
  have a : ContinuousAt (fun z : V => (C.d s,z)) r := continuousAt_const.prodMk_nhds continuousAt_id
  have b : ∀ᶠ x in 𝓝 (C.c.symm (C.d s,r)), FlatAt H x := by
    rw [show (C.d s,r) = C.c (u.map s) from C.point u hs,C.c.left_inv hs]
    exact hH s
  have c := (C.c.continuousAt_symm ht).eventually b
  filter_upwards [a.eventually (C.c.open_target.eventually_mem ht),a.eventually c] with z hz hh
  have hd := (C.smooth_lift H hz).differentiableAt (by simp)
  rw [curvature_tensor hd (hv.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero)]
  refine constant_curvature hd ?_ _ _
  intro a b
  have he := C.flat_axes_at H (C.c.map_target hz) hh a b
  rwa [C.c.right_inv hz] at he

end NonlinearBKNMorphism.Linearization.RealChart
