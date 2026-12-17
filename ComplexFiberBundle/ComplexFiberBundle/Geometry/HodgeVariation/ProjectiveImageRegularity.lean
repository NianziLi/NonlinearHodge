import ComplexFiberBundle.Geometry.HodgeVariation.CentralProjectorRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveFamilyCharts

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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

open IsManifold ChartedSpace DeRhamCharts.SliceCoordinates
set_option synthInstance.maxHeartbeats 250000

section Change
variable {D V W : Type*} [TopologicalSpace D]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [ChartedSpace W D] [IsManifold 𝓘(ℝ,W) ∞ D]

private theorem chart_real (e : OpenPartialHomeomorph D V) (L : V ≃L[ℂ] W)
    (h : e.transHomeomorph L.toHomeomorph ∈ _root_.atlas W D) {x : D} (hx : x ∈ e.source) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ e x := by
  have he : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (e.transHomeomorph L.toHomeomorph) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas h) hx
  have hi : L.symm ∘ e.transHomeomorph L.toHomeomorph = ⇑e :=
    funext fun y => L.symm_apply_apply (e y)
  rw [← hi]
  exact ((L.symm.contDiff.restrict_scalars ℝ).contDiffAt.contMDiffAt).comp x he

private theorem chart_real_inverse (e : OpenPartialHomeomorph D V) (L : V ≃L[ℂ] W)
    (h : e.transHomeomorph L.toHomeomorph ∈ _root_.atlas W D) {z : V} (hz : z ∈ e.target) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ e.symm z := by
  have ht : L z ∈ (e.transHomeomorph L.toHomeomorph).target := by
    change L.symm (L z) ∈ e.target
    rw [L.symm_apply_apply]; exact hz
  have he : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (e.transHomeomorph L.toHomeomorph).symm (L z) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas h) ht
  have hi : (e.transHomeomorph L.toHomeomorph).symm ∘ L = ⇑e.symm :=
    funext fun y => congrArg e.symm (L.symm_apply_apply y)
  rw [← hi]
  exact he.comp z (L.contDiff.restrict_scalars ℝ).contDiffAt.contMDiffAt

end Change

variable {d : ℕ} (hd : ∀ t, A.baseDimension t = d) (s : S)

theorem base_real (h : ∀ b, b ∈ (A.localChart s).e.source) :
    let _ := baseCharts A hd
    ContMDiff 𝓘(ℝ,Base d) 𝓘(ℝ,Base (A.baseDimension s)) ∞ (A.localChart s).e := by
  intro hbase
  let _ := baseRealManifold A hd
  exact fun b => chart_real (A.localChart s).e (baseLinear (hd s)) (by exact ⟨s,rfl⟩) (h b)

abbrev imageCoordinates (x : X) := ((A.localChart s).e (f x),(A.localChart s).j x)

theorem actual_slice (h : ∀ b, b ∈ (A.localChart s).e.source) (x : X) :
    ∃ i : ↥(A.localChart s).charts, x ∈ active (A.localChart s) i.val := by
  let P := A.localChart s
  have hx : (P.e (f x),P.j x) ∈ locus f P.e P.j := ⟨x,h _,rfl,rfl⟩
  obtain ⟨a,ha,hr⟩ := P.cover _ _ hx
  exact ⟨⟨a,ha⟩,h _,hr⟩

theorem image_real (h : ∀ b, b ∈ (A.localChart s).e.source) :
    let _ := totalCharts A hd
    ContMDiff 𝓘(ℝ,Base d × ℂ)
      𝓘(ℝ,Base (A.baseDimension s) × Mat (A.projectiveDimension s)) ∞
      (imageCoordinates A s) := by
  intro htotal
  let _ := totalRealManifold A hd
  intro x
  obtain ⟨i,hi⟩ := actual_slice A s h x
  let P := A.localChart s
  let u := total P i.val A.continuous
  have hu : x ∈ u.source := hi
  have hd' : ContMDiffAt 𝓘(ℝ,Base d × ℂ) 𝓘(ℝ,Base (A.baseDimension s) × ℂ) ∞ u x :=
    chart_real u (totalLinear (hd s)) (by exact ⟨s,i,rfl⟩) hu
  have hr : ContDiff ℝ ∞ (realCoordinates (d := A.baseDimension s)) :=
    contDiff_fst.prodMk (coords.contDiff.comp contDiff_snd)
  have hm : ContDiffAt ℝ ∞ (fun z => (z.1,i.val.g (realCoordinates z))) (u x) :=
    contDiffAt_fst.prodMk ((i.val.cg.contDiffAt
      (i.val.op.mem_nhds hi.2.1)).comp (f := realCoordinates) (u x) hr.contDiffAt)
  apply (hm.contMDiffAt.comp x hd').congr_of_eventuallyEq
  filter_upwards [u.open_source.mem_nhds hu] with y hy
  exact Prod.ext rfl hy.2.2.symm

theorem of_image_real (h : ∀ b, b ∈ (A.localChart s).e.source)
    (m : M → X) (hc : Continuous m)
    (hr : ContMDiff I
      𝓘(ℝ,Base (A.baseDimension s) × Mat (A.projectiveDimension s)) ∞
      (imageCoordinates A s ∘ m)) :
    let _ := totalCharts A hd
    ContMDiff I 𝓘(ℝ,Base d × ℂ) ∞ m := by
  intro htotal
  let _ := totalRealManifold A hd
  intro x
  obtain ⟨i,hi⟩ := actual_slice A s h (m x)
  let P := A.localChart s
  let u := total P i.val A.continuous
  have hu : m x ∈ u.source := hi
  have hd' : ContMDiffAt 𝓘(ℝ,Base (A.baseDimension s) × ℂ) 𝓘(ℝ,Base d × ℂ) ∞ u.symm
      (u (m x)) := chart_real_inverse u (totalLinear (hd s)) (by exact ⟨s,i,rfl⟩) (u.map_source hu)
  have hk : ContDiffAt ℝ ∞ i.val.k (P.j (m x)) := by
    have h' := i.val.ck _ hi.2.1
    rw [hi.2.2] at h'
    exact h'
  have hm : ContDiffAt ℝ ∞ (fun z => (z.1,coords.symm (i.val.k z.2)))
      (imageCoordinates A s (m x)) :=
    contDiffAt_fst.prodMk (coords.symm.contDiff.contDiffAt.comp _
      (hk.comp (f := Prod.snd) _ contDiffAt_snd))
  have hg : ContMDiffAt I 𝓘(ℝ,Base (A.baseDimension s) × ℂ) ∞ (u ∘ m) x :=
    hm.contMDiffAt.comp (f := imageCoordinates A s ∘ m) x (hr x)
  apply (hd'.comp (f := u ∘ m) x hg).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (u.open_source.mem_nhds hu)] with z hz
  exact (u.left_inv hz).symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
