import ComplexFiberBundle.Geometry.HodgeVariation.DeRhamFiberTangent
import ComplexFiberBundle.Geometry.HodgeVariation.DeRhamTopology

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {A : SmoothProjectiveCurves f}
  {L : ComplexLieChart e} {C : CurveCoordinates A}

open scoped Manifold
open scoped ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

open NonlinearHodge.PaperGeometry.MultiComplexRegularity


theorem chartPoint_open (B : QuotientChart L C) :
    Topology.IsOpenEmbedding (chartPoint B) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · apply chart_continuous
    exact ChartPlot.of_saturated (classifying_stable L C) B.saturated
      (fun z => B.regular (classifying_stable L C) ⟨z,rfl⟩)
  · intro a b h
    exact B.inj (congrArg Subtype.val h)
  · intro V hV
    have ho : IsOpen (B.c '' V) := (B.open_iff V).mpr hV
    have he : chartPoint B '' V = Subtype.val ⁻¹' (B.c '' V) := by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,ht,rfl⟩
      · rintro ⟨t,ht,he⟩
        exact ⟨t,ht,Subtype.ext he⟩
    rw [he]
    exact ho.preimage continuous_subtype_val

abbrev FiberSpace (L : ComplexLieChart e) (C : CurveCoordinates A) (s : S) :=
  {z : SmoothPart L C // z.val.1 = s}

/-- Restrict a straightening to the actual fiber. The image is open
for the topology of the moduli space, restricted to the fiber. -/
theorem fiber_model (B : QuotientChart L C) (x : B.D.Pts) {s : S}
    (T : Submodule ℝ (Coord B.D.dim))
    (a : OpenPartialHomeomorph (Coord B.D.dim) (Coord B.D.dim))
    (ha : x.val ∈ a.source) (he : ∀ᶠ t in 𝓝 x, (B.c t).1 = s ↔ a t.val ∈ T)
    (hx : (B.c x).1 = s) :
    ∃ W : Set T, IsOpen W ∧ ∃ F : W → FiberSpace L C s,
      Topology.IsOpenEmbedding F ∧
      (∀ w : W, w.val.val ∈ a.target ∧
        ∃ t : B.D.Pts, t.val = a.symm w.val.val ∧ B.c t = (F w).val.val) ∧
      (⟨chartPoint B x,hx⟩ : FiberSpace L C s) ∈ range F := by
  obtain ⟨U,hU,ho,hxU⟩ := _root_.mem_nhds_iff.mp he
  let V := Subtype.val '' U
  have hV : IsOpen V := B.openD.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  let W := {w : T | w.val ∈ a.target ∧ a.symm w.val ∈ V}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have h₁ : ContinuousAt (fun v : T => v.val) w := continuous_subtype_val.continuousAt
    have h₂ := (a.symm.continuousAt hw.1).comp h₁
    filter_upwards [h₁.eventually (a.open_target.eventually_mem hw.1),
      h₂.eventually (hV.eventually_mem hw.2)] with v hv hv'
    exact ⟨hv,hv'⟩
  have hf : ∀ w : W, ∃ t : B.D.Pts, t ∈ U ∧ t.val = a.symm w.val.val :=
    fun w => w.property.2
  choose j hj hj' using hf
  have ha' (w : W) : a (j w).val = w.val.val := by rw [hj',a.right_inv w.property.1]
  have hj₁ : ∀ w : W, (B.c (j w)).1 = s := by
    intro w
    apply (hU (hj w)).mpr
    rw [ha']
    exact w.val.property
  let F := fun w : W => (⟨chartPoint B (j w),hj₁ w⟩ : FiberSpace L C s)
  refine ⟨W,hW,F,?_,fun w => ⟨w.property.1,j w,hj' w,rfl⟩,?_⟩
  · apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    · have hc : Continuous j := by
        have hg : Continuous (fun w : W => w.val.val) :=
          continuous_subtype_val.comp continuous_subtype_val
        have hd : Continuous (fun w : W => (j w).val) := by
          apply (a.symm.continuousOn.comp_continuous hg (fun w => w.property.1)).congr
          exact fun w => (hj' w).symm
        exact hd.subtype_mk (fun w => (j w).property)
      exact ((chartPoint_open B).continuous.comp hc).subtype_mk (fun w => hj₁ w)
    · intro w v hw
      have hh : j w = j v := B.inj (congrArg (fun y : FiberSpace L C s => y.val.val) hw)
      apply Subtype.ext
      apply Subtype.ext
      rw [← ha' w,← ha' v,hh]
    · intro O hO
      obtain ⟨Z,hZ,eZ⟩ := isOpen_induced_iff.mp
        (hW.isOpenEmbedding_subtypeVal.isOpenMap _ hO)
      let D := {t : B.D.Pts | t ∈ U ∧ t.val ∈ a.source ∧ a t.val ∈ Z}
      have hD : IsOpen D := by
        apply isOpen_iff_mem_nhds.mpr
        intro t ht
        have hc := (a.continuousAt ht.2.1).comp
          (show ContinuousAt (fun v : B.D.Pts => v.val) t from
            continuous_subtype_val.continuousAt)
        filter_upwards [ho.mem_nhds ht.1,
          continuous_subtype_val.continuousAt.eventually
            (a.open_source.eventually_mem ht.2.1),
          hc.eventually (hZ.eventually_mem ht.2.2)] with y hy hy' hy''
        exact ⟨hy,hy',hy''⟩
      have ee : F '' O = Subtype.val ⁻¹' (chartPoint B '' D) := by
        ext y
        constructor
        · rintro ⟨w,hw,rfl⟩
          refine ⟨j w,⟨hj w,?_,?_⟩,rfl⟩
          · rw [hj']
            exact a.map_target w.property.1
          · rw [ha']
            change w.val ∈ Subtype.val ⁻¹' Z
            rw [eZ]
            exact ⟨w,hw,rfl⟩
        · rintro ⟨t,ht,hy⟩
          have hh : (B.c t).1 = s :=
            (congrArg (fun z : SmoothPart L C => z.val.1) hy).trans y.property
          let v : T := ⟨a t.val,(hU ht.1).mp hh⟩
          have hv : v ∈ Subtype.val ⁻¹' Z := ht.2.2
          rw [eZ] at hv
          obtain ⟨w,hw,eq⟩ := hv
          have eq' : w.val.val = a t.val := congrArg Subtype.val eq
          have h : j w = t := Subtype.ext (by rw [hj',eq',a.left_inv ht.2.1])
          refine ⟨w,hw,Subtype.ext ?_⟩
          change chartPoint B (j w) = y.val
          rwa [h]
      rw [ee]
      exact ((chartPoint_open B).isOpenMap D hD).preimage continuous_subtype_val
  · let w : T := ⟨a x.val,he.self_of_nhds.mp hx⟩
    have hw : w ∈ W := by
      refine ⟨a.map_source ha,?_⟩
      change a.symm (a x.val) ∈ V
      rw [a.left_inv ha]
      exact ⟨x,hxU,rfl⟩
    refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
    apply congrArg (chartPoint B)
    apply Subtype.ext
    exact (hj' ⟨w,hw⟩).trans (a.left_inv ha)

variable [T2Space G] [ConnectedSpace G]

/-- The de Rham equality of real tangent dimensions at every point
of the indicated smooth locus. T is realized by actual fiber velocities
and by an open parametrization of the fiber, obtained by restricting
the local straightening. -/
theorem deRhamFiberDimension {A : SmoothProjectiveCurves f}
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (s : S)
    (y : FiberSpace L (curveCoordinates A) s) :
    ∃ (B : QuotientChart L (curveCoordinates A)) (x : B.D.Pts),
      B.c x = y.val.val ∧
      ∃ T : Submodule ℝ (Coord B.D.dim),
        (∀ v, v ∈ T ↔ FiberVelocity B s x v) ∧
        (∃ a : OpenPartialHomeomorph (Coord B.D.dim) (Coord B.D.dim),
          x.val ∈ a.source ∧
          HasStrictFDerivAt a (ContinuousLinearMap.id ℂ _) x.val ∧
          HasStrictFDerivAt a.symm (ContinuousLinearMap.id ℂ _) (a x.val) ∧
          (∀ᶠ t in 𝓝 x, (B.c t).1 = s ↔ a t.val ∈ T) ∧
          ∃ W : Set T, IsOpen W ∧ ∃ F : W → FiberSpace L (curveCoordinates A) s,
            Topology.IsOpenEmbedding F ∧
            (∀ w : W, w.val.val ∈ a.target ∧
              ∃ t : B.D.Pts, t.val = a.symm w.val.val ∧ B.c t = (F w).val.val) ∧
            y ∈ range F) ∧
        Module.finrank ℝ (Coord B.D.dim) =
          Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T := by
  obtain ⟨B,x,hx⟩ := y.val.property
  have hs : (B.c x).1 = s := by rw [hx,y.property]
  obtain ⟨T,hT,⟨a,ha,hd,hd',he⟩,hdim⟩ := deRhamTangentDimension genus hsemi B x hs
  obtain ⟨W,hW,F,hF,hi,hy⟩ := fiber_model B x T a ha he hs
  refine ⟨B,x,hx,T,hT,⟨a,ha,hd,hd',he,W,hW,F,hF,hi,?_⟩,hdim⟩
  exact (show (⟨chartPoint B x,hs⟩ : FiberSpace L (curveCoordinates A) s) = y from
    Subtype.ext (Subtype.ext hx)) ▸ hy

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
