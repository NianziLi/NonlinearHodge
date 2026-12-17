import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonSmoothReadings
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
    {H : D ≃ Part L A U} {T : HolProduct L A s}
    {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    {r : S}

namespace ProductGerm

variable (k : ProductGerm H T C a B b r)

/-- The original representative, including its first component, is smooth
on a neighborhood in the original, fixed source and target charts. -/
theorem smooth_near (hs : SmoothInCharts H plots) (hbase : (H (C.c a)).val.val.1 = r) :
    ∀ᶠ z in 𝓝 a.val, ContDiffAt ℝ ∞ k.Z z := by
  obtain ⟨D,y,hy⟩ := (H (C.c a)).val.property
  have he : chartPoint D y = (H (C.c a)).val := Subtype.ext hy
  have hp : (D.c y).1 = r := by rw [hy,hbase]
  have ht : (D.c y).1 ∈ T.U := by rw [hy]; exact k.mem
  have eq : T.project ⟨chartPoint D y,ht⟩ = chartPoint B b :=
    (congrArg T.project (Subtype.ext he)).trans k.center
  obtain ⟨K,_,dK,eK⟩ := read_open T.isOpen T.project T.forward D B y b ht eq
  obtain ⟨F,_,hF,_,eF,_⟩ := hs.nearby he
  have tf : Tendsto F (𝓝 a.val) (𝓝 y.val) := by
    obtain ⟨_,_,_,_,_,df,_⟩ := eF.self_of_nhds
    rw [← hF]; exact df.continuousAt
  have eZ : k.Z =ᶠ[𝓝 a.val] (fun z => (projectionIn D r (F z),K (F z))) := by
    filter_upwards [k.reads,eF,tf.eventually eK] with z hz hf hk
    obtain ⟨u,w,hu,eu,ew,hw⟩ := hz
    obtain ⟨u',i,eu',ei,hi,_⟩ := hf
    obtain ⟨i',w',hi',ei',ew',hw'⟩ := hk
    have uu : u' = u := Subtype.ext (eu'.trans eu.symm)
    have ii : i' = i := Subtype.ext (ei'.trans ei.symm)
    subst u' i'
    have yy : (⟨(H (C.c u)).val,hu⟩ : Part L A T.U) = ⟨chartPoint D i,hi'⟩ :=
      Subtype.ext hi
    have ww := (chartPoint_open B).injective
      (ew.symm.trans ((congrArg T.project yy).trans hw'))
    rw [hw,T.base_eq,hi,← ei,projectionIn_apply,ei,ww,ew']
    rfl
  obtain ⟨Z,hZ,ho,hm⟩ := eventually_nhds_iff.mp (projection_regular D y hp).2.1
  have da := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
    ho (show DifferentiableOn ℂ (projectionIn D r) Z from fun z hz => (hZ z hz).differentiableWithinAt)
  filter_upwards [eF,tf.eventually (ho.eventually_mem hm),tf.eventually (dK.eventually (by simp)),
    eZ.eventuallyEq_nhds] with z hf hz dk heq
  obtain ⟨_,_,_,_,_,df,_⟩ := hf
  have dp := ((da (F z) hz).contDiffAt (n := ∞)).restrict_scalars ℝ
  exact ((dp.comp z df).prodMk ((dk.of_le (show (∞ : ℕ∞ω) ≤ ω by simp)).comp z df)).congr_of_eventuallyEq heq

variable [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (ss : SemisimpleGroup G)

include genus ss in
/-- Recenter the actual comparison through each nearby point while keeping
the same marked product, the same source chart and the same ambient chart.
Only the base chart is recentered. -/
theorem recenter (hs : SmoothInCharts H plots) (hbase : (H (C.c a)).val.val.1 = r) :
    ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (w : B.D.Pts)
        (J : ProductGerm H T C u B w (H (C.c u)).val.val.1),
      u.val = z ∧ w.val = (k.Z z).2 ∧ ContDiffAt ℝ ∞ k.Z z ∧
      ∀ v, (J.E v).2.val = (fderiv ℝ k.Z z v).2 := by
  filter_upwards [eventually_eventually_nhds.mpr k.reads,k.smooth_near hs hbase] with z hz dz
  obtain ⟨u,w,hu,eu,ew,hw⟩ := hz.self_of_nhds
  subst z
  obtain ⟨F,E,hF,dF,hv,eF⟩ := HolProduct.compose_differential genus ss H T hs C u B w rfl hu ew
  have hws : (B.c w).1 = s := by
    change (chartPoint B w).val.1 = s
    rw [← ew]
    exact (T.τ ⟨(H (C.c u)).val,hu⟩).2.property
  let J : ProductGerm H T C u B w (H (C.c u)).val.val.1 :=
    ⟨hu,ew,fun v => (fiberVelocity_iff genus ss B w hws v).symm,F,E,hF,dF,hv,eF⟩
  refine ⟨u,w,J,rfl,by rw [hw],dz,?_⟩
  have eq : (fun t => (J.Z t).2) =ᶠ[𝓝 u.val] fun t => (k.Z t).2 := by
    filter_upwards [J.reads,hz] with t ht ht'
    obtain ⟨i,j,_,ei,hj,ej⟩ := ht
    obtain ⟨i',j',_,ei',hj',ej'⟩ := ht'
    have ii : i' = i := Subtype.ext (ei'.trans ei.symm)
    subst i'
    have jj := (chartPoint_open B).injective (hj.symm.trans hj')
    rw [ej,ej',jj]
  have hd := J.diff.hasFDerivAt.snd.unique
    (((dz.differentiableAt (by simp)).hasFDerivAt.snd).congr_of_eventuallyEq eq)
  intro v
  have hh := DFunLike.congr_fun hd v
  change (fderiv ℝ J.Z u.val v).2 = (fderiv ℝ k.Z u.val v).2 at hh
  rw [J.velocity] at hh
  exact hh

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
