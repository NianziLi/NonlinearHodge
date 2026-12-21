import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCurvatures
import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity

/-!
# Lie brackets in coordinates for a total almost complex structure

The real charts on the manifold and the holomorphic charts may have
different models. We use the inverse coordinate map to check smoothness
and the forward map to compare brackets. Only differentiability of the
coordinate expressions is needed for the latter comparison.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates.Chart

open Filter Set VectorField
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 900000

variable {D E X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace D X]
  {J : X → D →ₗ[ℝ] D} (c : Chart J E)

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

theorem inverse_actual {x : X} (hx : x ∈ c.e.source) :
    (realD D E c.e x).inverse = realD E D c.e.symm (c.e x) := by
  apply ContinuousLinearMap.inverse_eq
  · have h := c.right (c.e.map_source hx)
    rw [c.e.left_inv hx] at h
    exact ContinuousLinearMap.ext h
  · exact ContinuousLinearMap.ext (c.left hx)

theorem inverse_coordinate {z : E} (hz : z ∈ c.e.target) :
    (realD E D c.e.symm z).inverse = realD D E c.e (c.e.symm z) := by
  apply ContinuousLinearMap.inverse_eq
  · have h := c.left (c.e.map_target hz)
    rw [c.e.right_inv hz] at h
    exact ContinuousLinearMap.ext h
  · exact ContinuousLinearMap.ext (c.right hz)

variable [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ X]
  {x : X} {V W : X → D}

theorem field_diff [FiniteDimensional ℝ E] [CompleteSpace E] (hc : ContMDiffOn ID IE ∞ c.e c.e.source)
    (hx : x ∈ c.e.source)
    (hV : ContMDiffAt ID (ID).tangent ∞
      (fun y => (⟨y,V y⟩ : TangentBundle ID X)) x) :
    DifferentiableAt ℝ (c.field V) (c.e x) := by
  let z := c.e x
  have hz := c.e.map_source hx
  have he : ContMDiffAt IE ID ∞ c.e.symm z :=
    (c.smooth_symm hc).contMDiffAt (c.e.open_target.mem_nhds hz)
  have h : ContMDiffAt ID (ID).tangent ∞
      (fun y => (⟨y,V y⟩ : TangentBundle ID X)) (c.e.symm z) := by
    rwa [show c.e.symm z = x from c.e.left_inv hx]
  have hb : Function.Bijective (realD E D c.e.symm z) :=
    ⟨(c.right hz).injective, (c.left hx).surjective⟩
  have hi : (mfderiv IE ID c.e.symm z).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (realD E D c.e.symm z).toLinearMap hb).toContinuousLinearEquiv,rfl⟩
  have hp := ContMDiffAt.mpullback_vectorField_preimage
    (V := fun y => V y) h he hi (by simp)
  have ha := (mdifferentiableAt_totalSpace IE _).mp (hp.mdifferentiableAt (by simp))
  have hd : DifferentiableAt ℝ (fun y : E => (show E from
      mpullback IE ID c.e.symm (fun t => V t) y)) z := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    simpa only [trivializationAt_model_space_apply] using! ha.2
  apply hd.congr_of_eventuallyEq
  filter_upwards [c.e.open_target.mem_nhds hz] with y hy
  exact congrArg (fun L : D →L[ℝ] E => L (V (c.e.symm y))) (c.inverse_coordinate hy).symm

theorem bracket (hc : ContMDiffOn ID IE ∞ c.e c.e.source) (hx : x ∈ c.e.source)
    (hv : DifferentiableAt ℝ (c.field V) (c.e x))
    (hw : DifferentiableAt ℝ (c.field W) (c.e x)) :
    realD D E c.e x (mlieBracket ID (fun t => V t) (fun t => W t) x) =
      lieBracket ℝ (c.field V) (c.field W) (c.e x) := by
  let _ := FiniteDimensional.completeSpace ℝ D
  have hmin : minSmoothness ℝ 2 = 2 := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold ID (minSmoothness ℝ 2) X := by rw [hmin]; infer_instance
  have diff (A : X → D) (ha : DifferentiableAt ℝ (c.field A) (c.e x)) :
      MDifferentiableAt IE (IE).tangent (fun t => (⟨t,c.field A t⟩ : TangentBundle IE E))
        (c.e x) := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_id,by
      simpa only [trivializationAt_model_space_apply] using! ha.mdifferentiableAt⟩
  have rel (A : X → D) : mpullback ID IE c.e (fun t => c.field A t) =ᶠ[𝓝 x]
      (fun t => A t) := by
    filter_upwards [c.e.open_source.mem_nhds hx] with y hy
    change (realD D E c.e y).inverse (c.field A (c.e y)) = A y
    rw [c.inverse_actual hy,field,c.e.left_inv hy]
    exact c.left hy _
  have h := mpullback_mlieBracket (I := ID) (I' := IE) (x₀ := x) (f := ⇑c.e)
    (V := fun y => c.field V y) (W := fun y => c.field W y) (diff V hv) (diff W hw)
    (hc.contMDiffAt (c.e.open_source.mem_nhds hx)) (by rw [hmin]; simp)
  have h' := h.trans ((rel V).mlieBracket_vectorField_eq (rel W))
  rw [← h']
  change realD D E c.e x ((realD D E c.e x).inverse _) = _
  rw [c.inverse_actual hx]
  have hr := c.right (c.e.map_source hx)
  rw [c.e.left_inv hx] at hr
  refine (hr _).trans ?_
  have e := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := E)
    (V := fun y => c.field V y) (W := fun y => c.field W y) (s := univ)
  rw [lieBracketWithin_univ] at e
  exact congrFun e (c.e x)

end NonlinearBKNMorphism.Graphs.ComplexCoordinates.Chart
