import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHodgeCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilySard
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open OrbitDefect.Marked.FamilyParam
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}


namespace RadialCoordinates

variable {s : S} (R : RadialCoordinates A genus L s)
local instance centeredPhiBaseTopology : TopologicalSpace R.Base := R.top

/-- The projective base coordinate sends its own center to zero. -/
theorem common_center (A : SmoothProjectiveCurves f) (r : S) :
    (Common.base A).c r r = 0 := by
  change Common.lin _ ((A.localChart r).e r) = 0
  rw [(A.localChart r).center,map_zero]

/-- The classifying map of the marked family, in the source coordinates
of the projective presentation and target coordinates translated by
the value at the center. -/
theorem center_phi (r : S) (hr : r ∈ R.N.domain)
    (b : R.Base) (he : R.φ ⟨r,hr⟩ = b) :
    ∃ m : Coord (A.baseDimension r) → Coord (R.T.dim b),
      m 0 = 0 ∧ AnalyticAt ℂ m 0 ∧
      ∀ᶠ x in 𝓝 r, ∀ hx : x ∈ R.N.domain,
        m ((Common.base A).c r x) = R.T.c b (R.φ ⟨x,hx⟩) - R.T.c b b := by
  let c := (Common.base A).c r
  have hc : r ∈ c.source := (Common.base A).mem r
  have hz : c r = 0 := common_center A r
  let U := c.target ∩ c.symm ⁻¹' R.N.domain
  have ho : IsOpen U := c.symm.isOpen_inter_preimage R.N.isOpen
  have hu : c r ∈ U := ⟨c.map_source hc,show c.symm (c r) ∈ R.N.domain by
    rwa [c.left_inv hc]⟩
  let T := openParam U ho
  let t : T.Pts := ⟨c r,hu⟩
  let p : T.Pts → ↥R.N.domain := fun y => ⟨c.symm y.val,y.property.2⟩
  have hp : R.M.plots T p := by
    apply R.basePlots
    refine ⟨c.symm.continuousOn.comp_continuous continuous_subtype_val
      (fun y => y.property.1),?_⟩
    intro y i hi
    refine ⟨(Common.base A).c i ∘ c.symm,?_,Eventually.of_forall fun _ => rfl⟩
    filter_upwards [(c.symm.isOpen_inter_preimage ((Common.base A).c i).open_source).eventually_mem
      (show y.val ∈ c.target ∩ c.symm ⁻¹' ((Common.base A).c i).source from
        ⟨y.property.1,hi⟩)] with z h
    exact (Common.base A).change r i z h.1 h.2
  have ht : R.φ (p t) = b := (congrArg R.φ (Subtype.ext (c.left_inv hc))).trans he
  obtain ⟨g,hg,hv⟩ := (R.classified.map hp).2 t b
    (show R.φ (p t) ∈ (R.T.c b).source by rw [ht]; exact R.T.mem b)
  obtain ⟨V,hV,oV,mV⟩ := mem_nhds_iff.mp hg
  have ha : AnalyticAt ℂ g (c r) := differentiableOn_analyticOnNhd oV
    (fun z h => (show DifferentiableAt ℂ g z from hV h).differentiableWithinAt) _ mV
  have h₀ : g (c r) = R.T.c b b :=
    hv.self_of_nhds.trans (congrArg (R.T.c b) ht)
  refine ⟨fun z => g z - R.T.c b b,?_,?_,?_⟩
  · exact sub_eq_zero.mpr ((congrArg g hz.symm).trans h₀)
  · have hA : AnalyticAt ℂ g 0 := (congrArg (AnalyticAt ℂ g) hz).mp ha
    exact hA.sub analyticAt_const
  · have hn : Subtype.val '' {y : T.Pts | g y.val = R.T.c b (R.φ (p y))} ∈
        𝓝 (c r) := ho.isOpenMap_subtype_val.image_mem_nhds hv
    filter_upwards [c.open_source.eventually_mem hc,(c.continuousAt hc).eventually hn] with x h hx
    intro hx'
    obtain ⟨y,hy,hy'⟩ := hx
    have hpy : p y = ⟨x,hx'⟩ :=
      Subtype.ext ((congrArg c.symm hy').trans (c.left_inv h))
    have H : g y.val = R.T.c b (R.φ (p y)) := hy
    rw [hy',hpy] at H
    exact congrArg (fun z => z - R.T.c b b) H

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
