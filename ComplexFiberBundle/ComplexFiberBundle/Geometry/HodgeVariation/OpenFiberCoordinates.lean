import ComplexFiberBundle.Geometry.HodgeVariation.RadialDirectMarking
import ComplexFiberBundle.Geometry.HodgeVariation.OpenProjectiveFamily

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective

set_option maxHeartbeats 2400000
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f) (hn : ∀ t, Nonempty (CurveFiber f t))
  {s t : S}

variable {U : Set S} (oU : IsOpen U)
set_option synthInstance.maxHeartbeats 250000

/-- Restrict the very same projective chart to the open family. -/
def lifted_slice (u : ↥U) (i : ↥(A.localChart u.val).charts) :
    ↥((openFamily A hn U oU).localChart u).charts :=
  ⟨OpenFamily.slice A oU u i.val,⟨i.val,i.property,rfl⟩⟩

theorem open_bihol (u : ↥U) :
    let _ := charts A hn u.val
    let _ := charts (openFamily A hn U oU) (open_nonempty f hn U) u
    HolomorphicMap (openFiber f U u) ∧ HolomorphicMap (openFiber f U u).symm := by
  intro hX hY
  let α := openFiber f U u
  let R := openFamily A hn U oU
  let hR := open_nonempty f hn U
  have transport (x : CurveFiber f u.val) :
      ∃ v : OpenPartialHomeomorph (CurveFiber (openProjection f U) u) ℂ,
        α.symm x ∈ v.source ∧ (∀ y, v y = chartAt ℂ x (α y)) ∧
        AnalyticAt ℂ (v ∘ (chartAt ℂ (α.symm x)).symm) (chartAt ℂ (α.symm x) (α.symm x)) ∧
        AnalyticAt ℂ (chartAt ℂ (α.symm x) ∘ v.symm) (v (α.symm x)) := by
    let i := sliceAt A x.val
    let r : ↥U := ⟨f x.val,by rw [x.property]; exact u.property⟩
    let j := lifted_slice A hn oU r i
    let c := Common.center (curveCoordinates A) x.val
    let y := α.symm x
    let v := Common.disc (R.localChart r) j.val c hR R.continuous u
    have hv : y ∈ v.source := by
      have ho : x ∈ (Common.disc (A.localChart (f x.val)) i.val c hn A.continuous u.val).source :=
        mem_chart_source ℂ x
      refine ⟨ho.1,?_⟩
      exact (OpenFamily.slice_rep A oU r i.val).mpr
        ⟨ho.2,(OpenFamily.chart A oU r).map_source (show openProjection f U y.val ∈
          (OpenFamily.chart A oU r).source from ho.1)⟩
    have hy := mem_chart_source ℂ y
    let t := openProjection f U y.val
    let k := sliceAt R y.val
    let d := Common.center (curveCoordinates R) y.val
    exact ⟨v,hv,fun z => rfl,disc_hol R hR u t r k j d c y hy hv,
      disc_hol R hR u r t j k c d y hv hy⟩
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := α.symm.surjective y
    change AnalyticAt ℂ (chartAt ℂ (α (α.symm x)) ∘ α ∘ (chartAt ℂ (α.symm x)).symm) _
    rw [α.apply_symm_apply]
    obtain ⟨v,_,hv,hd,_⟩ := transport x
    exact hd.congr (Eventually.of_forall fun z => hv _)
  · intro x
    obtain ⟨v,hv,he,_,hd⟩ := transport x
    have hc : v (α.symm x) = chartAt ℂ x x := by rw [he,α.apply_symm_apply]
    rw [hc] at hd
    apply hd.congr
    let i := chartAt ℂ x
    have hx : x ∈ i.source := mem_chart_source ℂ x
    have h₁ : α.symm (i.symm (i x)) ∈ v.source := by rw [i.left_inv hx]; exact hv
    filter_upwards [i.open_target.mem_nhds (i.map_source hx),
      (α.symm.continuous.continuousAt.comp (i.continuousAt_symm (i.map_source hx)))
        (v.open_source.mem_nhds h₁)] with z hz hz'
    have h₂ : v (α.symm (i.symm z)) = z := by rw [he,α.apply_symm_apply]; exact i.right_inv hz
    have h₃ : v.symm z = α.symm (i.symm z) := by
      exact (congrArg v.symm h₂.symm).trans (v.left_inv hz')
    change chartAt ℂ (α.symm x) (v.symm z) = chartAt ℂ (α.symm x) (α.symm (i.symm z))
    rw [h₃]

theorem open_direct (u : ↥U) {Z : Type*} [TopologicalSpace Z] [ChartedSpace Plane Z]
    {o : SurfaceOrientation Z} {m : Z ≃ₜ CurveFiber f u.val}
    (hm : let _ := charts A hn u.val; DirectMark o m) :
    let _ := charts (openFamily A hn U oU) (open_nonempty f hn U) u
    DirectMark o (m.trans (openFiber f U u).symm) := by
  intro hY
  let _ := charts A hn u.val
  obtain ⟨ha,hb⟩ := open_bihol A hn oU u
  refine ⟨(hol_smooth hb).comp hm.smooth,hm.inverse.comp (hol_smooth ha),?_⟩
  intro p hp
  exact (preserves_positive hb ha ((hm.smooth _).comp _ hp)).trans (hm.preserves p hp)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
