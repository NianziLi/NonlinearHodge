import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchCover
import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchZero

/-!
# Constancy of the number of sheets

Two regular values in a chart ball can be joined by two straight
segments avoiding the critical values. Their common endpoint can
be chosen outside two null cones. Thus the dense open regular locus
of a connected base is itself connected.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.CompactBranch

open Set Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

variable {D B T S : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    {p : T → S} (hp : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

local notation "I₁" => 𝓘(ℂ,D)
local notation "I₂" => 𝓘(ℂ,B)

open MeasureTheory

set_option maxHeartbeats 1200000

private theorem dense_connected [ConnectedSpace S] {W : Set S} (hw : Dense W)
    (h : ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ W)) :
    IsConnected W := by
  refine ⟨hw.nonempty,?_⟩
  intro A B ha hb hsub h₁ h₂
  by_contra hn
  have hc : IsOpen (closure (W ∩ A)) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U,ho,hu,hp⟩ := h x
    obtain ⟨z,hz,hz',hz''⟩ := mem_closure_iff.mp hx U ho hu
    refine mem_of_superset (ho.mem_nhds hu) ((hw.open_subset_closure_inter ho).trans
      (closure_mono ?_))
    intro y hy
    refine ⟨hy.2,?_⟩
    rcases hsub hy.2 with hA|hB
    · exact hA
    obtain ⟨w,hw',hm⟩ := hp A B ha hb (inter_subset_right.trans hsub)
      ⟨z,⟨hz,hz'⟩,hz''⟩ ⟨y,hy,hB⟩
    exact (hn ⟨w,hw'.2,hm⟩).elim
  have he := (show IsClopen (closure (W ∩ A)) from ⟨isClosed_closure,hc⟩).eq_univ h₁.closure
  obtain ⟨y,_,hy⟩ := h₂
  have hy' : y ∈ closure (W ∩ A) := by rw [he]; trivial
  obtain ⟨z,hz,hz',hz''⟩ := mem_closure_iff.mp hy' B hb hy
  exact hn ⟨z,hz',hz'',hz⟩

omit [FiniteDimensional ℂ D] in
private theorem avoids {Z : Set D} {x y : D} (hx : x ∉ Z) (hy : y ∉ cone x Z) :
    segment ℝ x y ⊆ Zᶜ := by
  rw [segment_eq_image']
  rintro _ ⟨t,_,rfl⟩ h
  by_cases ht : t = 0
  · exact hx (by simpa [ht] using h)
  apply hy
  refine ⟨_,h,t⁻¹,?_⟩
  rw [add_sub_cancel_left,inv_smul_smul₀ ht,add_sub_cancel]

omit [FiniteDimensional ℂ D] in
private theorem avoid_two {Z : Set D} [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure] (h : ∀ b : D, μ (cone b Z) = 0)
    (x : D) {r : ℝ} (hr : 0 < r) : IsPreconnected (Metric.ball x r ∩ Zᶜ) := by
  apply isPreconnected_of_forall_pair
  intro a ha c hc
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_ne_zero μ ⟨x,Metric.mem_ball_self hr⟩)
    (ae_restrict_of_ae (show ∀ᵐ y ∂μ, y ∉ (cone a Z ∪ cone c Z) by
      rw [ae_iff]
      simp only [not_not,Set.ofPred_mem_eq]
      exact measure_union_null (h a) (h c)))
  refine ⟨segment ℝ a y ∪ segment ℝ c y,union_subset ?_ ?_,
    Or.inl (left_mem_segment ..),Or.inr (left_mem_segment ..),
    IsPreconnected.union y (right_mem_segment ..) (right_mem_segment ..)
      (convex_segment ..).isPreconnected (convex_segment ..).isPreconnected⟩
  · exact subset_inter ((convex_ball x r).segment_subset ha.1 hy)
      (avoids ha.2 (fun h => hy' (Or.inl h)))
  · exact subset_inter ((convex_ball x r).segment_subset hc.1 hy)
      (avoids hc.2 (fun h => hy' (Or.inr h)))

variable [SecondCountableTopology T] (hd : ∀ s : S, IsDiscrete (p ⁻¹' {s}))

omit [SecondCountableTopology T] [FiniteDimensional ℂ D] [FiniteDimensional ℂ B]
  [IsManifold I₁ 1 T] [IsManifold I₂ 1 S] in
include hd hp in
theorem isolated (e : B ≃L[ℂ] D) (a : T) (s : S)
    (z : D) (hz : z ∈ domain D B p a s) :
    ∀ᶠ y in 𝓝 z, (e ∘ expression D B p a s) y = (e ∘ expression D B p a s) z → y = z := by
  let c := chartAt B s
  let k := chartAt D a
  let x := k.symm z
  obtain ⟨U,ho,hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (hd (p x)) x
    (show x ∈ p ⁻¹' {p x} from rfl)
  have hx : x ∈ U := (show x ∈ U ∩ (p ⁻¹' {p x}) by rw [hU]; rfl).1
  filter_upwards [(domain_open hp a s).eventually_mem hz,
    (k.symm.continuousAt hz.1).eventually (ho.eventually_mem hx)] with y hy hy'
  intro h
  have he : p (k.symm y) = p x := c.injOn hy.2 hz.2 (e.injective h)
  exact k.symm.injOn hy.1 hz.1 (show k.symm y ∈ ({x} : Set T) by rw [← hU]; exact ⟨hy',he⟩)

include hp hd in
private theorem chart_cone [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure] (e : B ≃L[ℂ] D) (s : S) (b : D) :
    μ (cone b ((e ∘ chartAt B s) '' ((chartAt B s).source ∩ branch D B p))) = 0 := by
  obtain ⟨R,hR,hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun a : T => (chartAt D a).source)
    (fun a => (chartAt D a).open_source.mem_nhds (mem_chart_source _ _))
  let F := fun a : T => e ∘ expression D B p a s
  let A := fun a : T => F a '' (domain D B p a s ∩ jac (F a) ⁻¹' {0})
  have hh (a : T) : μ (cone b (A a)) = 0 := critical_cone μ b
    (domain_open hp a s) (fun z hz => (e.toContinuousLinearMap.analyticAt _).comp
    (expression_analytic hp a s z hz)) (isolated hp hd e a s)
  refine measure_mono_null (t := ⋃ a ∈ R, cone b (A a)) ?_
    ((measure_biUnion_null_iff hR).mpr fun a _ => hh a)
  rintro _ ⟨_,⟨_,⟨hz,⟨x,hx,rfl⟩⟩,rfl⟩,t,rfl⟩
  obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp
    (show x ∈ ⋃ a ∈ R, (chartAt D a).source by rw [hcov]; trivial)
  have hu : chartAt D a x ∈ domain D B p a s := by
    refine ⟨(chartAt D a).map_source hx',?_⟩
    change p ((chartAt D a).symm _) ∈ (chartAt B s).source
    rwa [(chartAt D a).left_inv hx']
  refine mem_iUnion₂.mpr ⟨a,ha,_,⟨chartAt D a x,⟨hu,(jac_zero hp e a s hu).mpr ?_⟩,?_⟩,t,rfl⟩
  · rwa [(chartAt D a).left_inv hx']
  · simp only [F,expression,Function.comp_apply,(chartAt D a).left_inv hx']

include hp hd in
theorem regular_neighborhood (dim : Module.finrank ℂ D = Module.finrank ℂ B)
    (s : S) {W : Set S} (hw : W ∈ 𝓝 s) :
    ∃ U : Set S, IsOpen U ∧ s ∈ U ∧ U ⊆ W ∧ IsPreconnected (U ∩ (branch D B p)ᶜ) := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  let _ : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
  let μ : Measure D := Measure.addHaar
  let e := ContinuousLinearEquiv.ofFinrankEq dim.symm
  let c := chartAt B s
  let g := e ∘ c
  let h := c.symm ∘ e.symm
  let Z := g '' (c.source ∩ branch D B p)
  have hs : s ∈ c.source := mem_chart_source _ _
  have hg : e.symm (g s) ∈ c.target := by
    rw [show e.symm (g s) = c s from e.symm_apply_apply _]
    exact c.map_source hs
  have hh : h (g s) = s := by simp only [h,g,Function.comp_apply,e.symm_apply_apply,c.left_inv hs]
  have hc₀ : ContinuousAt h (g s) := (c.symm.continuousAt hg).comp e.symm.continuousAt
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem
    ((c.open_target.preimage e.symm.continuous).mem_nhds (show g s ∈ e.symm ⁻¹' c.target from hg))
    (hc₀.preimage_mem_nhds (show W ∈ 𝓝 (h (g s)) from hh.symm ▸ hw)))
  let A := Metric.ball (g s) r
  let U := c.source ∩ g ⁻¹' A
  have ho : IsOpen U := c.isOpen_inter_preimage (Metric.isOpen_ball.preimage e.continuous)
  have hU : s ∈ U := ⟨hs,Metric.mem_ball_self hr⟩
  have hc : ContinuousOn h (A ∩ Zᶜ) :=
    c.symm.continuousOn.comp e.symm.continuous.continuousOn (fun _ hx => (hsub hx.1).1)
  have he : U ∩ (branch D B p)ᶜ = h '' (A ∩ Zᶜ) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hx'⟩,hn⟩
      refine ⟨g x,⟨hx',?_⟩,by simp only [g,h,Function.comp_apply,e.symm_apply_apply,c.left_inv hx]⟩
      rintro ⟨y,⟨hy,hy'⟩,he⟩
      exact hn (c.injOn hy hx (e.injective he) ▸ hy')
    · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      have hz₀ : e.symm z ∈ c.target := (hsub hz).1
      have hx : h z ∈ c.source := c.map_target hz₀
      have hf : g (h z) = z := by
        simp only [g,h,Function.comp_apply,c.right_inv hz₀,e.apply_symm_apply]
      exact ⟨⟨hx,show g (h z) ∈ A from hf.symm ▸ hz⟩,fun hu => hz' ⟨_,⟨hx,hu⟩,hf⟩⟩
  refine ⟨U,ho,hU,?_,he.symm ▸ (avoid_two μ (chart_cone hp hd μ e s) (g s) hr).image h hc⟩
  intro y hy
  have hw' : h (g y) ∈ W := (hsub hy.2).2
  simpa only [h,g,Function.comp_apply,e.symm_apply_apply,c.left_inv hy.1] using hw'

include hp hd in
theorem regular_connected [ConnectedSpace S]
    (dim : Module.finrank ℂ D = Module.finrank ℂ B) :
    IsConnected (branch D B p)ᶜ := by
  apply dense_connected (regular_values_dense hp dim)
  intro s
  obtain ⟨U,ho,hU,_,hc⟩ := regular_neighborhood hp hd dim s (W := univ) univ_mem
  exact ⟨U,ho,hU,hc⟩

variable [ConnectedSpace S] [T2Space S] [T2Space T] [CompactSpace T]

include hp hd in
theorem finite_degree (dim : Module.finrank ℂ D = Module.finrank ℂ B)
    (onto : Function.Surjective p) :
    ∃ d : ℕ, 0 < d ∧ ∀ s ∉ branch D B p, (p ⁻¹' {s}).ncard = d := by
  have hc := regular_connected hp hd dim
  obtain ⟨s,hs⟩ := hc.nonempty
  have hu : (p ⁻¹' {s}).Nonempty := by obtain ⟨x,rfl⟩ := onto s; exact ⟨x,rfl⟩
  let f := fun y => (p ⁻¹' {y}).ncard
  exact ⟨f s,(Set.ncard_pos (finite_fibers hp hd s)).mpr hu,fun _ h =>
    Subexamples.MultiSection.sheets_constant (covering hp).2.1 hc.isPreconnected h hs⟩

end NonlinearBKNMorphism.Subfibrations.CompactBranch
