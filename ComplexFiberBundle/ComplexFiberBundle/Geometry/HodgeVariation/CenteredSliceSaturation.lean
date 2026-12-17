import ComplexFiberBundle.Geometry.HodgeVariation.SliceOrbifoldRegular
import ComplexFiberBundle.Geometry.HodgeVariation.SaturatedComponents

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open Marked Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


namespace FiniteSlices
variable {X : Type*} (O : FiniteSlices X)

open private pin_hol pin_mem from ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

/-- An actual classifying family on some neighborhood of each center. -/
def CenterFamilies (r : Plots X) : Prop :=
  ∀ i, ∃ W : Set (Coord (O.d i)), ∃ hW : IsOpen W,
    0 ∈ W ∧ W ⊆ O.U i ∧ r (openParam W hW) (fun t => O.label i t.val)

def Centered : Prop :=
  ∀ i x, ∃ j, O.label j 0 = O.w i x

private theorem local_change (ho : O.OverlapHol) (i j : O.I) (T : Parameter)
    (k : T.Pts → (O.dom i).Pts) (hk : ParamHol T (O.dom i) k)
    (x : T.Pts) (he : O.label j 0 = O.w i (k x))
    (W : Set (Coord (O.d j))) (hW : IsOpen W) (hz : 0 ∈ W) :
    ∃ V : Set T.Pts, ∃ hV : IsOpen V, x ∈ V ∧
      ∃ f : (paramPart T V hV).Pts → (openParam W hW).Pts,
        ParamHol (paramPart T V hV) (openParam W hW) f ∧
          ∀ y, O.label j (f y).val = O.w i (k (pin T V hV y)) := by
  obtain ⟨a,ha,ea,la⟩ := ho i j (k x) (O.center j) he.symm
  obtain ⟨g,hg,eg⟩ := ParamAt.precomp hk x ha
  have hx : g x.val ∈ W := by
    rw [eg.self_of_nhds]
    change (a (k x)).val ∈ W
    rw [ea]
    exact hz
  have h : ∀ᶠ y in 𝓝 x,
      (∀ᶠ z in 𝓝 y.val, DifferentiableAt ℂ g z) ∧ g y.val ∈ W ∧
      O.label j (g y.val) = O.w i (k y) := by
    have hv : ContinuousAt (fun y : T.Pts => y.val) x := continuous_subtype_val.continuousAt
    filter_upwards [hv.eventually hg.eventually_nhds,hv.eventually
      (hg.self_of_nhds.continuousAt.eventually (hW.eventually_mem hx)),eg,
      hk.1.continuousAt.eventually la] with y hy hw ey ly
    exact ⟨hy,hw,by rw [ey]; exact ly⟩
  obtain ⟨V,hv,hV,xV⟩ := _root_.mem_nhds_iff.mp h
  let A := paramPart T V hV
  have hm (z : A.Pts) := hv (pin_mem T V hV z)
  let f : A.Pts → (openParam W hW).Pts := fun z => ⟨g z.val,(hm z).2.1⟩
  refine ⟨V,hV,xV,f,⟨?_,?_⟩,fun z => (hm z).2.2⟩
  · refine continuous_iff_continuousAt.mpr (fun z => tendsto_subtype_rng.mpr ?_)
    have hc : ContinuousAt g z.val := (hm z).1.self_of_nhds.continuousAt
    exact (hc.comp (continuous_subtype_val.continuousAt (x := z))).tendsto
  · exact fun z => ⟨g,(hm z).1,Eventually.of_forall fun _ => rfl⟩

theorem center_saturated (ho : O.OverlapHol) (hc : O.Centered)
    {r : Plots X} (hr : ParamStable r) (h : O.CenterFamilies r)
    (i : O.I) : Saturated r (O.dom i) (O.w i) := by
  apply Saturated.locality r
  intro T k hk x
  obtain ⟨j,hj⟩ := hc i (k x)
  obtain ⟨W,hW,hz,_,hrw⟩ := h j
  obtain ⟨V,hV,xV,f,hf,ef⟩ := O.local_change ho i j T k hk x hj W hW hz
  refine ⟨V,hV,xV,Descent.family_map hr _ _ ?_⟩
  rw [← funext ef]
  exact hr _ _ _ f hrw hf

theorem saturated_shrink (ho : O.OverlapHol) (hc : O.Centered)
    (R : FiniteSlices X) (h₁ : ∀ j, O.maps (R.dom j) (R.w j))
    (h₂ : O.CenterFamilies R.maps) :
    Saturated R.maps = Saturated O.maps := by
  have hl := O.center_saturated ho hc R.stable h₂
  funext T q
  apply propext
  constructor
  · intro h D k hk F nF sF dF u hu
    apply h D k hk F u
    exact fun C j hj y hy => hu C j hj y (R.transfer O.stable h₁ hy)
  · intro h D k hk F nF sF dF u hu
    apply h D k hk F u
    intro C j hj y hy
    have hsat := O.transfer (Descent.stable R.maps) hl hy
    exact hsat C id (ParamHol.ident C) F (fun z => u (j z))
      (fun L l le a ha => hu L _ (ParamHol.comp hj le) a ha)

end FiniteSlices

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
