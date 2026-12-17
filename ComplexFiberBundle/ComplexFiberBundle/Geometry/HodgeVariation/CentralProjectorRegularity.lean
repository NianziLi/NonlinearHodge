import ComplexFiberBundle.Geometry.HodgeVariation.RadialDirectMarking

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

omit [TopologicalSpace S] in
theorem smooth_restricted {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Set V}
    {g : M → V} {k : V → W} (hg : ContMDiff I 𝓘(ℝ,V) ∞ g)
    (hk : ContDiffOn ℝ ∞ k D) (hr : ∀ z : M, g z ∈ D) :
    ContMDiff I 𝓘(ℝ,W) ∞ (k ∘ g) := by
  intro x
  exact ((hk.contMDiffOn (g x) (hr x)).comp x
    (hg x).contMDiffWithinAt (show MapsTo g univ D from fun y _ => hr y)).contMDiffAt
      univ_mem

theorem centered_slice (x : CurveFiber f s) :
    ∃ i : ↥(A.localChart s).charts, x ∈ (disk A hn i s).source := by
  let P := A.localChart s
  have hx : (0,P.j x.val) ∈ locus f P.e P.j :=
    ⟨x.val,by rw [x.property]; exact P.mem,by rw [x.property,P.center],rfl⟩
  obtain ⟨a,ha,hr⟩ := P.cover 0 _ hx
  refine ⟨⟨a,ha⟩,?_⟩
  change f x.val ∈ P.e.source ∧ a.Rep (P.e (f x.val)) (P.j x.val)
  rw [x.property,P.center]
  exact ⟨P.mem,hr⟩

abbrev J (s : S) (x : CurveFiber f s) := (A.localChart s).j x.val

theorem smooth_projector (s : S) :
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,Mat (A.projectiveDimension s)) ∞ (J A s) := by
  let _ := charts A hn s
  let _ := smoothCharts (CurveFiber f s)
  intro _ _ x
  obtain ⟨a,ha⟩ := centered_slice A hn x
  let u := real (disk A hn a s)
  let v := chartAt Plane x
  have hu : x ∈ u.source := ha
  have hv : x ∈ v.source := mem_chart_source Plane x
  have hc : ContinuousAt (J A s) x := by
    have hm : f x.val ∈ (A.localChart s).e.source := by rw [x.property]; exact (A.localChart s).mem
    exact ((A.localChart s).continuous_j.continuousAt
      ((A.localChart s).e.open_source.preimage A.continuous |>.mem_nhds hm)).comp
        continuous_subtype_val.continuousAt
  refine contMDiffAt_iff.mpr ⟨hc,ContDiffAt.contDiffWithinAt ?_⟩
  have he : ((0:Base (A.baseDimension s)),u x) ∈ a.val.U := by
    have hr := ha.2.1
    rw [x.property,(A.localChart s).center] at hr
    change (0,real (disk A hn a s) x) ∈ _
    rw [disk_apply]
    exact hr
  have hm : ((0:Base (A.baseDimension s)),u (v.symm (v x))) ∈ a.val.U := by
    rw [v.left_inv hv]; exact he
  have hd : ContDiffAt ℝ ∞ (u ∘ v.symm) (v x) := (disk_changes A hn a x ha).1.smooth
  have dg : ContDiffAt ℝ ∞ (fun z => a.val.g (0,u (v.symm z))) (v x) :=
    (a.val.cg.contDiffAt (a.val.op.mem_nhds hm)).comp
      (f := fun z => (0,u (v.symm z))) _ (contDiffAt_const.prodMk hd)
  apply dg.congr_of_eventuallyEq
  have hvu : v.symm (v x) ∈ u.source := by rw [v.left_inv hv]; exact hu
  filter_upwards [(v.continuousAt_symm (v.map_source hv)) (u.open_source.mem_nhds hvu)]
    with z hz
  have hh := disk_symm A hn a (u.map_source hz)
  change (A.localChart s).j (u.symm (u (v.symm z))).val = _ at hh
  rw [u.left_inv hz] at hh
  exact hh

theorem smooth_into_center {ρ : M → CurveFiber f s} (hc : Continuous ρ)
    (hJ : ContMDiff I 𝓘(ℝ,Mat (A.projectiveDimension s)) ∞ (J A s ∘ ρ)) :
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    ContMDiff I 𝓘(ℝ,Plane) ∞ ρ := by
  let _ := charts A hn s
  let _ := smoothCharts (CurveFiber f s)
  intro _ _ x
  obtain ⟨a,ha⟩ := centered_slice A hn (ρ x)
  let u := real (disk A hn a s)
  let v := chartAt Plane (ρ x)
  have hu : ρ x ∈ u.source := ha
  have hd : ContDiffAt ℝ ∞ (v ∘ u.symm) (u (ρ x)) := (disk_changes A hn a (ρ x) ha).2.smooth
  have hk : ContDiffAt ℝ ∞ a.val.k (J A s (ρ x)) := by
    have h := a.val.ck _ ha.2.1
    rw [ha.2.2] at h
    exact h
  have huρ : ContMDiffAt I 𝓘(ℝ,Plane) ∞ (u ∘ ρ) x :=
    (hk.contMDiffAt.comp (f := J A s ∘ ρ) x (hJ x)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => disk_apply A hn a (ρ z))
  refine contMDiffAt_iff_target.mpr ⟨hc.continuousAt,?_⟩
  apply (hd.contMDiffAt.comp (f := u ∘ ρ) x huρ).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (u.open_source.mem_nhds hu)] with z hz
  change v (ρ z) = v (u.symm (u (ρ z)))
  rw [u.left_inv hz]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
