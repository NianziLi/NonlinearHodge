import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSlices

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open Marked Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace FiniteSlices

variable {X : Type*} (O : FiniteSlices X)

/-- At representatives of the same point, there is a germ of a
holomorphic change of uniformizer preserving the labels. -/
def OverlapHol : Prop :=
  ∀ i j (p : (O.dom i).Pts) (q : (O.dom j).Pts), O.w i p = O.w j q →
    ∃ a : (O.dom i).Pts → (O.dom j).Pts,
      ParamAt (O.dom i) (fun z => (a z).val) p ∧ a p = q ∧
        ∀ᶠ z in 𝓝 p, O.w j (a z) = O.w i z

open private pin_hol pin_mem from ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

private theorem continuous_val {P Q : Parameter} {a : P.Pts → Q.Pts}
    {p : P.Pts} (h : ParamAt P (fun z => (a z).val) p) : ContinuousAt a p := by
  obtain ⟨u,hu,eu⟩ := h
  have hv : ContinuousAt (fun z : P.Pts => u z.val) p :=
    hu.self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt
  exact tendsto_subtype_rng.mpr (hv.congr eu)

/-- A plot with values in the restricted chart has holomorphic
coordinates. The plot parameter can be a reduced analytic locus. -/
theorem read_restriction (ho : O.OverlapHol) (i : O.I) (W : Set (O.dom i).Pts)
    (hw : IsOpen W) (hi : InjOn (O.w i) W)
    (Q : Parameter) (a : Q.Pts → (paramPart (O.dom i) W hw).Pts)
    (ha : O.maps Q (fun z => O.w i (pin (O.dom i) W hw (a z)))) :
    ParamHol Q (paramPart (O.dom i) W hw) a := by
  obtain ⟨j,b,hb,he⟩ := ha
  let t := pin (O.dom i) W hw ∘ a
  have ht (x : Q.Pts) : O.w i (t x) = O.w j (b x) := congrFun he x
  have hm (x : Q.Pts) : t x ∈ W := pin_mem _ _ hw (a x)
  have hd (x : Q.Pts) : ParamAt Q (fun z => (a z).val) x := by
    obtain ⟨u,hu,eu,hwu⟩ := ho j i (b x) (t x) (ht x).symm
    have hv : ContinuousAt u (b x) := continuous_val hu
    have huW : ∀ᶠ y in 𝓝 (b x), u y ∈ W := hv.eventually
      (hw.eventually_mem (show u (b x) ∈ W by rw [eu]; exact hm x))
    obtain ⟨g,hg,eg⟩ := ParamAt.precomp hb x hu
    refine ⟨g,hg,?_⟩
    filter_upwards [eg,hb.1.continuousAt.eventually huW,hb.1.continuousAt.eventually hwu]
      with y hy hyW hy'
    have h := hi hyW (hm y) (hy'.trans (ht y).symm)
    exact hy.trans (congrArg (fun v : (O.dom i).Pts => v.val) h)
  exact ⟨continuous_iff_continuousAt.mpr (fun x => continuous_val (hd x)),hd⟩

/-- Every point of local injectivity of a uniformizer has a smooth
chart for the quotient detected by invariant holomorphic functions. -/
theorem regular_at (ho : O.OverlapHol) (i : O.I) (p : (O.dom i).Pts)
    (hi : ∃ W ∈ 𝓝 p, InjOn (O.chart i).w W) :
    RegularPoint (Saturated O.maps) (O.w i p) := by
  obtain ⟨V,hV,hV'⟩ := hi
  obtain ⟨W,hW,hw,hp⟩ := _root_.mem_nhds_iff.mp hV
  have hinj : InjOn (O.w i) W := hV'.mono hW
  let P := O.dom i
  let D := paramPart P W hw
  let c := O.w i ∘ pin P W hw
  have hd : IsOpen D.region := (O.op i).isOpenMap_subtype_val W hw
  have hc : O.maps D c := O.stable P D (O.w i) (pin P W hw) (O.uniformizer i)
    (pin_hol P W hw)
  have hci : Function.Injective c := by
    intro a b hab
    exact Subtype.ext (congrArg (fun t : P.Pts => t.val)
      (hinj (pin_mem P W hw a) (pin_mem P W hw b) hab))
  have hop : PlotOpen O.maps (range c) := by
    have h : range c = O.w i '' W := by
      ext z
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨_,pin_mem P W hw x,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x.val,x,hx,rfl⟩,rfl⟩
    rw [h]
    exact (O.chart i).open_restriction W hw
  refine ⟨D,c,hd,hci,⟨⟨p.val,p,hp,rfl⟩,rfl⟩,
    fun _ _ hq => saturated_preimage_open hop hq, ?_⟩
  intro Q a
  refine ⟨fun ha => Descent.family_map O.stable Q _ (O.stable D Q c a hc ha), ?_⟩
  exact coordinates_of_saturated O.stable hci hop (O.read_restriction ho i W hw hinj) a

theorem regular_of_local_inj (ho : O.OverlapHol) (i : O.I)
    (hi : ∃ W ∈ 𝓝 (O.center i), InjOn (O.chart i).w W) :
    RegularPoint (Saturated O.maps) (O.label i 0) :=
  O.regular_at ho i (O.center i) hi

end FiniteSlices
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
