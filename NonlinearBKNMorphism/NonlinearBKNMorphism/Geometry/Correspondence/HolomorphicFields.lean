import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsMorphisms

/-!
# Holomorphic vector fields in complex coordinates

In a chart the component of a field is obtained by applying the differential
of the chart to the field at the inverse image.  This is the tangent bundle
trivialization, and also the pullback of the field by the inverse chart.
The two descriptions give the differentiability and bracket tests used in
the realization of a holomorphic Higgs field.
-/

noncomputable section
open Bundle Filter Set VectorField NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.HolomorphicFields

variable (Y : ComplexManifold.{0})
local notation "J" => 𝓘(ℂ, Y.model)

/-- Components in the chart centered at `p`, prescribed on the chart target. -/
def inChart (p : Y.carrier) (V : HiggsMorphisms.Field Y) (z : Y.model) : Y.model :=
  mfderiv J J (chartAt Y.model p) ((chartAt Y.model p).symm z)
    (V ((chartAt Y.model p).symm z))

theorem inChart_apply (V : HiggsMorphisms.Field Y) (p x : Y.carrier)
    (hx : x ∈ (chartAt Y.model p).source) :
    inChart Y p V (chartAt Y.model p x) =
      mfderiv J J (chartAt Y.model p) x (V x) := by
  unfold inChart
  rw [(chartAt Y.model p).left_inv hx]

/-- A section of the tangent bundle is differentiable at a point exactly
when its components in any chart through that point are differentiable. -/
theorem mdifferentiableAt_iff (V : HiggsMorphisms.Field Y) (p x : Y.carrier)
    (hx : x ∈ (chartAt Y.model p).source) :
    MDifferentiableAt J (J).tangent
      (fun y => (⟨y,V y⟩ : TangentBundle J Y.carrier)) x ↔
      DifferentiableAt ℂ (inChart Y p V) (chartAt Y.model p x) := by
  let c := chartAt Y.model p
  let t := trivializationAt Y.model (TangentSpace J) p
  have ht : x ∈ t.baseSet := hx
  have hd := mdifferentiable_chart (I := J) p
  have he (y : Y.carrier) (hy : y ∈ c.source) :
      (t ⟨y,V y⟩).2 = inChart Y p V (c y) := by
    rw [← t.continuousLinearMapAt_apply_of_mem ℂ (show y ∈ t.baseSet from hy)]
    rw [inChart_apply Y V p y hy]
    exact congrArg (fun a => a (V y))
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := J) hy)
  refine (t.mdifferentiableAt_section_iff J V ht).trans ?_
  constructor
  · intro h
    apply MDifferentiableAt.differentiableAt
    have hc := hd.mdifferentiableAt_symm (c.map_source hx)
    have h' : MDifferentiableAt J J (fun y => (t ⟨y,V y⟩).2) (c.symm (c x)) := by
      rw [c.left_inv hx]
      exact h
    apply (h'.comp (c x) hc).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z hz
    exact ((he _ (c.map_target hz)).trans (congrArg (inChart Y p V) (c.right_inv hz))).symm
  · intro h
    apply (h.mdifferentiableAt.comp x (hd.mdifferentiableAt hx)).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact he y hy

theorem mdifferentiableAt_symm_iff (V : HiggsMorphisms.Field Y)
    (p : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target) :
    MDifferentiableAt J (J).tangent
      (fun y => (⟨y,V y⟩ : TangentBundle J Y.carrier)) ((chartAt Y.model p).symm z) ↔
      DifferentiableAt ℂ (inChart Y p V) z := by
  rw [mdifferentiableAt_iff Y V p _ ((chartAt Y.model p).map_target hz),
    (chartAt Y.model p).right_inv hz]

/-- The holomorphic section condition on an open set, tested in all charts. -/
theorem mdifferentiableOn_iff (V : HiggsMorphisms.Field Y)
    {U : Set Y.carrier} (hU : IsOpen U) :
    MDifferentiableOn J (J).tangent (fun y => (⟨y,V y⟩ : TangentBundle J Y.carrier)) U ↔
      ∀ p z, z ∈ (chartAt Y.model p).target → (chartAt Y.model p).symm z ∈ U →
        DifferentiableAt ℂ (inChart Y p V) z := by
  constructor
  · exact fun h p z hz hzU => (mdifferentiableAt_symm_iff Y V p z hz).mp
      (h.mdifferentiableAt (hU.mem_nhds hzU))
  · intro h x hx
    have hxc := mem_chart_source Y.model x
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (mdifferentiableAt_iff Y V x x hxc).mpr
    exact h x _ ((chartAt Y.model x).map_source hxc) (by rwa [(chartAt Y.model x).left_inv hxc])

/-- The derivative defining the chart components is the inverse derivative
appearing in pullback of vector fields by the inverse chart. -/
theorem mpullback_symm (V : HiggsMorphisms.Field Y) (p : Y.carrier) (z : Y.model)
    (hz : z ∈ (chartAt Y.model p).target) :
    mpullback J J (chartAt Y.model p).symm V z = inChart Y p V z := by
  let e := (mdifferentiable_chart (I := J) p).symm.mfderiv hz
  change e.toContinuousLinearMap.inverse (V ((chartAt Y.model p).symm z)) = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

/-- The manifold bracket in any chart agrees with the complex Lie bracket
of the components. Only differentiability at the evaluation point is needed. -/
theorem bracket_inChart_symm (V W : HiggsMorphisms.Field Y) (p : Y.carrier)
    (z : Y.model) (hz : z ∈ (chartAt Y.model p).target)
    (hV : MDifferentiableAt J (J).tangent (fun y => (⟨y,V y⟩ : TangentBundle J Y.carrier))
      ((chartAt Y.model p).symm z))
    (hW : MDifferentiableAt J (J).tangent (fun y => (⟨y,W y⟩ : TangentBundle J Y.carrier))
      ((chartAt Y.model p).symm z)) :
    inChart Y p (mlieBracket J V W) z =
      lieBracket ℂ (inChart Y p V) (inChart Y p W) z := by
  let c := chartAt Y.model p
  let _ := FiniteDimensional.completeSpace ℂ Y.model
  have hmin : minSmoothness ℂ 2 = 2 := by
    simp [minSmoothness,show IsRCLikeNormedField ℂ from inferInstance]
  let _ : IsManifold J (minSmoothness ℂ 2) Y.carrier := by rw [hmin]; infer_instance
  have hc : ContMDiffAt J J ⊤ c.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz
  have hb := mpullback_mlieBracket (I := J) (I' := J) (f := ⇑c.symm) (x₀ := z)
    (V := V) (W := W) hV hW hc (by rw [hmin]; simp)
  let a (F : HiggsMorphisms.Field Y) (u : Y.model) : TangentSpace J u := inChart Y p F u
  have he (F : HiggsMorphisms.Field Y) :
      mpullback J J c.symm F =ᶠ[𝓝 z] a F := by
    filter_upwards [c.open_target.mem_nhds hz] with u hu
    exact mpullback_symm Y F p u hu
  have h := hb.trans ((he V).mlieBracket_vectorField_eq (he W))
  have hm := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℂ) (E := Y.model)
    (V := a V) (W := a W) (s := univ)
  rw [lieBracketWithin_univ] at hm
  exact (mpullback_symm Y _ p z hz).symm.trans (h.trans (congrFun hm z))

theorem bracket_inChart (V W : HiggsMorphisms.Field Y) (p x : Y.carrier)
    (hx : x ∈ (chartAt Y.model p).source)
    (hV : MDifferentiableAt J (J).tangent (fun y => (⟨y,V y⟩ : TangentBundle J Y.carrier)) x)
    (hW : MDifferentiableAt J (J).tangent (fun y => (⟨y,W y⟩ : TangentBundle J Y.carrier)) x) :
    mfderiv J J (chartAt Y.model p) x (mlieBracket J V W x) =
      lieBracket ℂ (inChart Y p V) (inChart Y p W) (chartAt Y.model p x) := by
  rw [← inChart_apply Y (mlieBracket J V W) p x hx]
  exact bracket_inChart_symm Y V W p _ ((chartAt Y.model p).map_source hx)
    (by rwa [(chartAt Y.model p).left_inv hx]) (by rwa [(chartAt Y.model p).left_inv hx])

end NonlinearBKNMorphism.HolomorphicFields
