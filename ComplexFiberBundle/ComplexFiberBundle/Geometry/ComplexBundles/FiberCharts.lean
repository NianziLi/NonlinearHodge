import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedFrames

/-! # Adapted coordinates on a fiber of a holomorphic fibration -/

noncomputable section
open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι}
  (k : Atlas (E := E) (B := B) f U V)

def Fiber (f : X → S) (s : S) := {x : X // f x = s}

instance (s : S) : TopologicalSpace (Fiber f s) :=
  inferInstanceAs (TopologicalSpace {x : X // f x = s})

variable (s : S) (i : ι)

/-- Coordinates of a point of the chosen fiber belong to the fixed-base
slice of the adapted chart target. -/
def fiberTarget : Set V :=
  (fun z => (k.base i s, z)) ⁻¹' (k.chart i).target

theorem open_fiberTarget : IsOpen (k.fiberTarget s i) :=
  (k.chart i).open_target.preimage (continuous_const.prodMk continuous_id)

theorem chart_fiber_fst (x : Fiber f s) (hx : x.val ∈ U.U i) :
    (k.chart i x.val).1 = k.base i s := by
  change {x : X // f x = s} at x
  exact (k.adapted i ⟨x.val, hx⟩).trans (congrArg (k.base i) x.property)

/-- The inverse adapted chart takes points of the fixed-base slice into the
chosen fiber. Injectivity of the base chart is essential here. -/
theorem inverseChart_lands_in_fiber (hs : s ∈ (k.base i).source)
    {z : V} (hz : z ∈ k.fiberTarget s i) :
    f ((k.chart i).symm (k.base i s, z)) = s := by
  have hz' : (k.base i s, z) ∈ (k.chart i).target := hz
  have hi : (k.chart i).symm (k.base i s, z) ∈ U.U i :=
    show (k.chart i).symm (k.base i s, z) ∈ (U.U i : Set X) by
      rw [← k.source i]
      exact (k.chart i).map_target hz'
  apply (k.base i).injOn (k.inBase i ⟨_, hi⟩) hs
  rw [← k.adapted i ⟨_, hi⟩, (k.chart i).right_inv hz']

open scoped Classical in
/-- Actual partial homeomorphism between a fiber and its adapted vertical
coordinate slice. The fallback value is used only off the chart target. -/
def fiberChart (anchor : Fiber f s) (hs : s ∈ (k.base i).source) :
    OpenPartialHomeomorph (Fiber f s) V where
  toFun x := (k.chart i x.val).2
  invFun z := if hz : z ∈ k.fiberTarget s i then
    ⟨(k.chart i).symm (k.base i s, z), k.inverseChart_lands_in_fiber s i hs hz⟩
    else anchor
  source := Subtype.val ⁻¹' (U.U i : Set X)
  target := k.fiberTarget s i
  map_source' := by
    intro x hx
    have ht := (k.chart i).map_source (show x.val ∈ (k.chart i).source from
      (k.source i).symm ▸ hx)
    have h := k.chart_fiber_fst s i x hx
    change (k.base i s, (k.chart i x.val).2) ∈ (k.chart i).target
    rwa [← h, Prod.mk.eta]
  map_target' := by
    intro z hz
    erw [dite_eq_left hz]
    change (k.chart i).symm (k.base i s, z) ∈ (U.U i : Set X)
    rw [← k.source i]
    exact (k.chart i).map_target hz
  left_inv' := by
    intro x hx
    have h := k.chart_fiber_fst s i x hx
    have hsx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hx
    have eq : (k.base i s, (k.chart i x.val).2) = k.chart i x.val := Prod.ext h.symm rfl
    have ht : (k.chart i x.val).2 ∈ k.fiberTarget s i := by
      change (k.base i s, (k.chart i x.val).2) ∈ (k.chart i).target
      rw [eq]
      exact (k.chart i).map_source hsx
    erw [dite_eq_left ht]
    apply Subtype.ext
    change (k.chart i).symm (k.base i s, (k.chart i x.val).2) = x.val
    rw [eq, (k.chart i).left_inv hsx]
  right_inv' := by
    intro z hz
    erw [dite_eq_left hz]
    exact congrArg Prod.snd ((k.chart i).right_inv hz)
  open_source := (U.U i).isOpen.preimage continuous_subtype_val
  open_target := k.open_fiberTarget s i
  continuousOn_toFun := by
    apply ContinuousOn.snd
    apply (k.chart i).continuousOn.comp continuous_subtype_val.continuousOn
    intro x hx
    exact (k.source i).symm ▸ hx
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have h : ContinuousOn (fun z => (k.chart i).symm (k.base i s, z))
        (k.fiberTarget s i) := (k.chart i).continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show Set.MapsTo (fun z => (k.base i s, z)) (k.fiberTarget s i) (k.chart i).target
        from fun _ hz => hz)
    convert continuousOn_iff_continuous_domRestrict.mp h using 1
    funext z
    change (if hz : z.val ∈ k.fiberTarget s i then
      (⟨(k.chart i).symm (k.base i s, z.val), k.inverseChart_lands_in_fiber s i hs hz⟩ : Fiber f s)
      else anchor).val = (k.chart i).symm (k.base i s, z.val)
    erw [dite_eq_left z.property]

/-- Fiber charts indexed by adapted charts with defined base coordinate.
Every point of the fiber lies in one such domain. -/
theorem fiberChart_cover (x : Fiber f s) :
    ∃ j : ι, x.val ∈ U.U j ∧ s ∈ (k.base j).source := by
  obtain ⟨j, hj⟩ := U.covers x.val
  have hxs : f x.val = s := x.property
  exact ⟨j, hj, hxs ▸ k.inBase j ⟨x.val, hj⟩⟩

/-- The actual charted space on the fiber. All fixed-base slices of the
given atlas belong to the resulting atlas. -/
def fiberChartedSpace : ChartedSpace V (Fiber f s) where
  atlas := {e | ∃ (j : ι) (anchor : Fiber f s) (h : s ∈ (k.base j).source),
    e = k.fiberChart s j anchor h}
  chartAt x := k.fiberChart s (Classical.choose (k.fiberChart_cover s x)) x
    (Classical.choose_spec (k.fiberChart_cover s x)).2
  mem_chart_source x := (Classical.choose_spec (k.fiberChart_cover s x)).1
  chart_mem_atlas x := ⟨_, x, _, rfl⟩

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
