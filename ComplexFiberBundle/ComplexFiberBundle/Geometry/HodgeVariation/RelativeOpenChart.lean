import ComplexFiberBundle.Geometry.HodgeVariation.RadialFamilyComparison

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts



open DiskParametrix
open MarkedPatch

open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open DeRhamCharts.SliceCoordinates

variable (hn : ∀ t, Nonempty (CurveFiber f t)) {U : Set S} (oU : IsOpen U)
  {d : ℕ} (hd : ∀ t, (openFamily A hn U oU).baseDimension t = d)
  {B : Type*} [TopologicalSpace B] {M : ComplexBase B} (τ : B → ↥U)

def readPoint (i : X) (w : B × ℂ) : ↥(f ⁻¹' U) :=
  ((openFiber f U (τ w.1)).symm
    ((Common.chart (curveCoordinates A) hn (τ w.1).val i).symm w.2)).val

omit [TopologicalSpace B] in
theorem readPoint_spec (i : X) {w : B × ℂ}
    (hw : w.2 ∈ (Common.chart (curveCoordinates A) hn (τ w.1).val i).target) :
    (readPoint A hn τ i w).val = (A.localChart (f i)).point (sliceAt A i).val
      ((A.localChart (f i)).e (τ w.1).val,w.2 + Common.center (curveCoordinates A) i) :=
  Common.inverse_val (A.localChart (f i)) (sliceAt A i).val
    (Common.center (curveCoordinates A) i) hn hw

theorem readPoint_cont (hτ : ComplexBase.Hol M (Common.base A) (fun t => (τ t).val))
    (i : X) {w : B × ℂ}
    (hw : w.2 ∈ (Common.chart (curveCoordinates A) hn (τ w.1).val i).target) :
    ContinuousAt (readPoint A hn τ i) w := by
  let P := A.localChart (f i)
  let l := sliceAt A i
  let c := Common.center (curveCoordinates A) i
  let κ (z : B × ℂ) := ((τ z.1).val,z.2)
  have hs : κ w ∈ Common.region P l.val c := hw
  have hc : Continuous κ := (hτ.1.comp continuous_fst).prodMk continuous_snd
  have hi : ContinuousAt (Common.input P c ∘ κ) w :=
    (Common.input_cont P c (p := κ w) hs.1).comp hc.continuousAt
  have hq := ((point_continuous P l.val).continuousAt
    ((domain_open P l.val).mem_nhds hs.2)).comp (f := Common.input P c ∘ κ) hi
  apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
  apply hq.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt ((Common.region_open P l.val c).mem_nhds hs)] with y hy
  exact readPoint_spec A hn τ i (w := y) hy

private theorem of_complex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E} (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ContDiffAt ℂ 1 f x := by
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact (differentiableOn_analyticOnNhd ho
    (fun y hy => (hu hy).differentiableWithinAt) _ hx).contDiffAt

theorem readPoint_hol (hτ : ComplexBase.Hol M (Common.base A) (fun t => (τ t).val))
    (i : X) (b : B) (z : Coord (M.dim b) × ℂ)
    (hz : z.1 ∈ (M.c b).target)
    (hw : z.2 ∈ (Common.chart (curveCoordinates A) hn (τ ((M.c b).symm z.1)).val i).target) :
    let _ := totalCharts (openFamily A hn U oU) hd
    ContMDiffAt 𝓘(ℂ,Coord (M.dim b) × ℂ) 𝓘(ℂ,Base d × ℂ) 1
      (fun q => readPoint A hn τ i ((M.c b).symm q.1,q.2)) z := by
  let R := openFamily A hn U oU
  let _ := totalCharts R hd
  let P := A.localChart (f i)
  let l := sliceAt A i
  let c := Common.center (curveCoordinates A) i
  let r (q : Coord (M.dim b) × ℂ) := ((M.c b).symm q.1,q.2)
  let F := readPoint A hn τ i ∘ r
  have hr : ContinuousAt r z :=
    (((M.c b).continuousAt_symm hz).comp continuousAt_fst).prodMk continuousAt_snd
  have hf : ContinuousAt F z :=
    (readPoint_cont A hn τ hτ i (w := r z) hw).comp (f := r) hr
  let k (q : Coord (M.dim b) × ℂ) := ((τ (r q).1).val,q.2)
  have hk : ContinuousAt k z :=
    (hτ.1.continuousAt.comp hr.fst).prodMk continuousAt_snd
  have hP : k z ∈ Common.region P l.val c := hw
  let g := Common.input P c ∘ k
  have he : ∀ᶠ q in 𝓝 z, (F q).val = P.point l.val (g q) := by
    filter_upwards [hk ((Common.region_open P l.val c).mem_nhds hP)] with q hq
    exact readPoint_spec A hn τ i (w := r q) hq
  have hs : ∀ᶠ q in 𝓝 z, DifferentiableAt ℂ g q := by
    have hh : ∀ᶠ q in 𝓝 z, q.1 ∈ (M.c b).target :=
      continuousAt_fst ((M.c b).open_target.mem_nhds hz)
    filter_upwards [hh,hk ((Common.region_open P l.val c).mem_nhds hP)] with q hq hq'
    let L := Common.lin (A.baseDimension (f i))
    have H := hτ.2 b (f i) q.1 hq hq'.1
    have dH := L.symm.differentiableAt.comp q (H.comp q differentiableAt_fst)
    have dy : DifferentiableAt ℂ (fun t => P.e (k t).1) q := by
      apply dH.congr_of_eventuallyEq
      exact Eventually.of_forall fun t => (L.symm_apply_apply (P.e (k t).1)).symm
    exact dy.prodMk (differentiableAt_snd.add_const c)
  have dg : ContDiffAt ℂ 1 g z := of_complex hs
  have target (u : ↥U) (j : ↥(R.localChart u).charts)
      (hy : F z ∈ (fullChart R hd u j).source) :
      ContDiffAt ℂ 1 (fullChart R hd u j ∘ F) z := by
    obtain ⟨a,ha,eq⟩ : ∃ a ∈ (A.localChart u.val).charts,
      OpenFamily.slice A oU u a = j.val := j.property
    have eq' : j = lifted_slice A hn oU u ⟨a,ha⟩ := Subtype.ext eq.symm
    subst j
    let Q := A.localChart u.val
    have hm : P.point l.val (g z) ∈ active Q a := by
      rw [← he.self_of_nhds]
      exact ⟨hy.1,hy.2.1.1,hy.2.2⟩
    have ht : ContDiffAt ℂ 1 (fun y => Q.coordinates a (P.point l.val y)) (g z) :=
      of_complex (transition_near P l.val A.continuous Q a
        (A.compatible _ _) l.property ha hP.2 hm)
    apply ((totalLinear (hd u)).contDiff.contDiffAt.comp z (ht.comp z dg)).congr_of_eventuallyEq
    filter_upwards [he] with y hy'
    exact congrArg (totalLinear (hd u) ∘ Q.coordinates a) hy'
  refine contMDiffAt_iff.mpr ⟨hf,?_⟩
  exact (target (openProjection f U (F z)) (sliceAt R (F z))
    (mem_chart_source (Base d × ℂ) (F z))).contDiffWithinAt

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
