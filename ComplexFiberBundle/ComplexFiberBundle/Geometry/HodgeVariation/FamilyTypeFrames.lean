import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyInFrames
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalGauge
import ComplexFiberBundle.Geometry.HodgeVariation.PartialSmoothGauges

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

variable {P E S G ι η Z F : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- In adapted holomorphic coordinates the differential of a local frame
satisfies the ordinary Cauchy–Riemann equation. Analytic regularity and the
smooth inverse chart then give smoothness in the original real atlas. -/
theorem inFrame_smooth {A : Atlas P E S G ι} {c : OpenPartialHomeomorph S ℂ}
    {u : FixedTensor ι E Z} {σ : ℂ → P} {z : ℂ} {H : Charts G Z η} {e : η} {j : ι}
    (h : ∀ᶠ y in 𝓝 z, ∃ w, Marked.inFrame A c u σ y w) (hp : fixedPair A H e F u)
    (hj : σ z ∈ (A.c j).source) : ContDiffAt ℝ ∞ ((A.c j) ∘ σ) z := by
  let s := (A.c j) ∘ σ
  let q := fun y => ((0 : Fin 0 → ℂ), s y)
  obtain ⟨_,hz⟩ := h.self_of_nhds
  have hc := hz.2.2.1
  have hs : ContinuousAt s z := ((A.c j).continuousAt hj).comp hc
  have hq : ContinuousAt q z := continuousAt_const.prodMk hs
  obtain ⟨C,_⟩ := hp.1.coordinates 0 (mem_univ _) j (s z) ((A.c j).map_source hj)
  have near : ∀ᶠ y in 𝓝 z, q y ∈ C.chart.source :=
    hq.eventually (C.chart.open_source.eventually_mem C.mem)
  have hol : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (C.chart ∘ q) y := by
    filter_upwards [h,near,hc.eventually ((A.c j).open_source.eventually_mem hj)]
      with y hy hq' hj'
    obtain ⟨_,hy⟩ := hy
    obtain ⟨hd,hJ⟩ := hy.2.2.2 j hj'
    have hC := (C.smooth.contDiffAt (C.chart.open_source.mem_nhds hq')).differentiableAt
      (by simp)
    have dq : HasFDerivAt q ((0 : ℂ →L[ℝ] (Fin 0 → ℂ)).prod (fderiv ℝ s y)) y :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : Fin 0 → ℂ) y).prodMk hd.hasFDerivAt
    have dc := hC.hasFDerivAt.comp y dq
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨dc.differentiableAt,?_⟩
    rw [dc.fderiv]
    have hI : fderiv ℝ s y Complex.I = u.J j (s y) (fderiv ℝ s y 1) := by
      simpa only [mul_one] using (hJ 1).1
    simpa [total,q,hI] using C.complexStructure (q y) hq' (0,fderiv ℝ s y 1)
  have han : AnalyticAt ℂ (C.chart ∘ q) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr hol
  have hreal : ContDiffAt ℝ ∞ (C.chart ∘ q) z := han.contDiffAt.restrict_scalars ℝ
  have hi := C.inverseSmooth.contDiffAt
    (C.chart.open_target.mem_nhds (C.chart.map_source C.mem))
  apply (hi.comp z hreal).snd.congr_of_eventuallyEq
  filter_upwards [near] with y hy
  exact congrArg Prod.snd (C.chart.left_inv hy).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι α F : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E S G ι} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {u : T.Pts → FixedTensor ι E Z} {fr : Marked.Frames T V α Z}

/-- Real smoothness of a holomorphic section written on a surface slice,
as measured in one local smooth trivialization of the underlying bundle. -/
private theorem lift_smooth {P : Type*} [TopologicalSpace P]
    {B : Atlas P E S G ι} {C : OpenPartialHomeomorph S ℂ}
    {v : FixedTensor ι E Z} {σ : ℂ → P} {x : S}
    (h : Principal B D H) (hp : fixedPair B H e F v)
    (hc : x ∈ C.source)
    (hs : ∀ j, x ∈ (D.c j).source →
      ContDiffAt ℝ ∞ (C ∘ (D.c j).symm) (D.c j x))
    (hσ : ∀ᶠ z in 𝓝 (C x), ∃ w, Marked.inFrame B C v σ z w) :
    SmoothGroupAt D H
      (fun y => ((ofPrincipal h).frame x y)⁻¹ * (patch h y).ρ (σ (C y))) x := by
  obtain ⟨_,hf⟩ := hσ.self_of_nhds
  refine section_smooth h (σ ∘ C) ?_ (hf.2.2.1.comp (C.continuousAt hc)) ?_
  · filter_upwards [C.open_source.eventually_mem hc,(C.continuousAt hc).eventually hσ]
      with y hy hy'
    obtain ⟨_,hz⟩ := hy'
    exact hz.2.1.trans (C.left_inv hy)
  · intro i j hi hj
    have hu := inFrame_smooth hσ hp hj
    have ht : ContDiffAt ℝ ∞ ((B.c j) ∘ σ) ((C ∘ (D.c i).symm) (D.c i x)) := by
      rwa [Function.comp_apply,(D.c i).left_inv hi]
    exact ht.comp _ (hs i hi)

/-- The same geometric marked family supplies the local smooth frames
for comparison of bundle types. No continuous variation of the pointwise
trivializations or common total space for different fibers is used. -/
theorem family_of_frames (h : ∀ t, Principal (A t) D H)
    (hp : ∀ t, fixedPair (A t) H e F (u t))
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (cover : ∀ t x, ∃ i, x ∈ (c t i).source)
    (ho : ∀ i, IsOpen {p : S × T.Pts | p.1 ∈ (c p.2 i).source})
    (hc : ∀ i (p : S × T.Pts), p.1 ∈ (c p.2 i).source →
      ContinuousAt (fun q : S × T.Pts => c q.2 i q.1) p)
    (hs : ∀ t i j x, x ∈ (c t i).source → x ∈ (D.c j).source →
      ContDiffAt ℝ ∞ ((c t i) ∘ (D.c j).symm) (D.c j x))
    (t₀ : T.Pts) : Nonempty (Family (fun t => ofPrincipal (h t)) t₀) := by
  choose I hI using cover t₀
  let L (i : S) (p : S × T.Pts) : Marked.Loc T := (c p.2 (I i) p.1,p.2)
  let z (i : S) := L i (i,t₀)
  let U (i : S) := {p : S × T.Pts | p.1 ∈ (c p.2 (I i)).source ∧
    L i p ∈ fr.domain (I i) (z i)}
  let σ (i : S) (p : S × T.Pts) : V p.2 := fr.lift (I i) (z i) p.2 (c p.2 (I i) p.1)
  let B (i : S) (p : S × T.Pts) := (patch (h p.2) p.1).ρ (σ i p)
  have hl (i : S) (p : S × T.Pts) (hi : p.1 ∈ (c p.2 (I i)).source) :
      ContinuousAt (L i) p := (hc (I i) p hi).prodMk_nhds continuousAt_snd
  have op (i : S) : IsOpen (U i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp'
    exact inter_mem ((ho (I i)).mem_nhds hp'.1) ((hl i p hp'.1).preimage_mem_nhds
      ((hf.1 (I i) (z i)).1.mem_nhds hp'.2))
  have hπ (i : S) (p : S × T.Pts) (hi : p ∈ U i) : (A p.2).π (σ i p) = p.1 :=
    (hf.2.1 (I i) (z i) (L i p) hi.2).1.2.1.trans ((c p.2 (I i)).left_inv hi.1)
  have htr (i j : S) (p : S × T.Pts) (hi : p ∈ U i) :
      Marked.transition (D := T) (X := fun _ => S) c (I i) (I j) (L i p) = L j p := by
    unfold Marked.transition L
    simp only [(c p.2 (I i)).left_inv hi.1]
  refine ⟨⟨U,op,fun i => ⟨hI i,(hf.1 (I i) (z i)).2
    ((c t₀ (I i)).map_source (hI i))⟩,B,?_,?_⟩⟩
  · intro i j p hi hj
    have hm : Marked.meets (D := T) (X := fun _ => S) c (I i) (I j) (L i p) := by
      change (c p.2 (I i)).symm (c p.2 (I i) p.1) ∈ (c p.2 (I j)).source
      rw [(c p.2 (I i)).left_inv hi.1]
      exact hj.1
    have hd : Marked.transition (D := T) (X := fun _ => S) c (I i) (I j) (L i p) ∈
        fr.domain (I j) (z j) := by rw [htr i j p hi]; exact hj.2
    obtain ⟨g,hg,he⟩ := hf.2.2 (I i) (z i) (I j) (z j) (L i p) hi.2 hm hd
    have heq : (fun q => (B i q)⁻¹ * B j q) =ᶠ[𝓝 p] g ∘ L i := by
      filter_upwards [(op i).eventually_mem hi,(hl i p hi.1).eventually he] with q hq e'
      apply frame_ratio (h q.2) (hπ i q hq)
      rw [htr i j q hq] at e'
      exact e'
    exact (hg.1.comp (hl i p hi.1)).congr heq.symm
  · intro i p hi
    have hσ : ∀ᶠ w in 𝓝 (c p.2 (I i) p.1), ∃ v,
        Marked.inFrame (A p.2) (c p.2 (I i)) (u p.2) (fr.lift (I i) (z i) p.2) w v := by
      have hz : ContinuousAt (fun w : ℂ => (w,p.2)) (c p.2 (I i) p.1) := by fun_prop
      filter_upwards [hz.eventually ((hf.1 (I i) (z i)).1.eventually_mem hi.2)] with w hw
      exact ⟨_,(hf.2.1 (I i) (z i) (w,p.2) hw).1⟩
    exact lift_smooth (h p.2) (hp p.2) hi.1
      (fun j hj => hs p.2 (I i) j p.1 hi.1 hj) hσ

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
