import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Covering.Basic
import NonlinearBKNMorphism.Examples.Subfibrations.FiniteCurveMap

/-!
# Unramified points and covering neighborhoods of curves

For holomorphic maps of Riemann surfaces, a point has nonzero derivative
exactly when the map is a local homeomorphism there. In the converse
direction we extend the inverse holomorphically across the center by
the removable singularity theorem.
-/

open Set Filter Topology
open scoped Manifold
namespace NonlinearBKNMorphism.Subexamples.MultiSection

private theorem analytic_local_homeomorph_regular (e : OpenPartialHomeomorph ℂ ℂ)
    {z : ℂ} (hz : z ∈ e.source) (h : AnalyticAt ℂ e z) :
    deriv e z ≠ 0 := by
  have hn : ∀ᶠ t in 𝓝[≠] z, deriv e t ≠ 0 := by
    have zero : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z := analyticAt_const
    refine (h.deriv.eventually_eq_or_eventually_ne zero).resolve_left ?_
    intro he
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
      ((e.open_source.eventually_mem hz).and (h.eventually_analyticAt.and he))
    have hc (t : ℂ) (ht : t ∈ Metric.ball z r) : e z = e t :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
        (fun _ hu => (hb hu).2.1.differentiableAt.differentiableWithinAt)
        (fun _ hu => (hb hu).2.2) (Metric.mem_ball_self hr) ht
    have : ∀ᶠ t in 𝓝[≠] z, False := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)] with t ht hm
      exact ht (e.injOn (hb hm).1 hz (hc t hm).symm)
    exact this.exists.elim fun _ hfalse => hfalse
  have hez := e.map_source hz
  have hi := e.symm.continuousAt hez
  have hi' : AnalyticAt ℂ e.symm (e z) := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hi
    have hv : ∀ᶠ w in 𝓝 (e z), AnalyticAt ℂ e (e.symm w) ∧
        (e.symm w ≠ z → deriv e (e.symm w) ≠ 0) := by
      have hs := h.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hn)
      have ht : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
        have HT : Tendsto e.symm (𝓝 (e z)) (𝓝 (e.symm (e z))) := hi
        rwa [e.left_inv hz] at HT
      exact ht.eventually hs
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (e.open_target.mem_nhds hez), hv.filter_mono nhdsWithin_le_nhds] with w hw he ha
    have hne : e.symm w ≠ z := fun hh => hw ((e.right_inv he).symm.trans (congrArg e hh))
    have hleft : ∀ᶠ t in 𝓝 (e.symm w), e.symm (e t) = t :=
      (e.open_source.eventually_mem (e.map_target he)).mono fun _ ht => e.left_inv ht
    have hd := ha.1.hasStrictDerivAt.to_local_left_inverse (ha.2 hne) hleft
    rw [e.right_inv he] at hd
    exact hd.hasDerivAt.differentiableAt
  have hh : e.symm ∘ e =ᶠ[𝓝 z] id :=
    (e.open_source.eventually_mem hz).mono fun _ ht => e.left_inv ht
  intro hzero
  have hd := (hi'.differentiableAt.hasDerivAt.comp z h.differentiableAt.hasDerivAt).deriv
  rw [hh.deriv_eq,deriv_id,hzero,mul_zero] at hd
  exact one_ne_zero hd

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] {π : M → S}

/-- No assumption of global injectivity, compactness or connectedness
is needed for this characterization. -/
theorem unramified_iff_local (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (x : M) :
    mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0 ↔ IsLocalHomeomorphOn π {x} := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (π x)
  let f : ℂ → ℂ := b ∘ π ∘ a.symm
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : π x ∈ b.source := mem_chart_source _ _
  have hf : AnalyticAt ℂ f (a x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hnear : ∀ᶠ y in 𝓝 x, π y ∈ b.source :=
      hπ.continuous.continuousAt (b.open_source.mem_nhds hb)
    filter_upwards [a.open_target.mem_nhds (a.map_source ha),
      (a.tendsto_symm ha).eventually hnear] with z hz hw
    have ha' : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) a.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) x).mdifferentiableAt_symm hz
    have hb' : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) b (π (a.symm z)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) (π x)).mdifferentiableAt hw
    exact ((hb'.comp _ (hπ _)).comp z ha').differentiableAt
  have hd : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x = fderiv ℂ f (a x) := by
    rw [(hπ x).mfderiv_abuse]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have he : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0 ↔ deriv f (a x) ≠ 0 := by
    rw [hd]
    exact not_congr ⟨fun h => by rw [deriv,h]; rfl,
      fun h => ContinuousLinearMap.ext_ring h⟩
  rw [he]
  have h₁ : IsLocalHomeomorphOn a.symm {a x} := by
    rintro _ rfl
    exact ⟨a.symm, a.map_source ha, rfl⟩
  have h₄ : IsLocalHomeomorphOn b b.source := fun _ hy => ⟨b,hy,rfl⟩
  have h₂ : a.symm '' {a x} = {x} := by rw [image_singleton,a.left_inv ha]
  have h₃ : MapsTo (π ∘ a.symm) {a x} b.source := by
    rintro _ rfl
    rw [Function.comp_apply,a.left_inv ha]
    exact hb
  constructor
  · intro hreg
    have hf' : IsLocalHomeomorphOn (b ∘ π ∘ a.symm) {a x} := by
      rintro _ rfl
      exact ⟨_,(hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hreg).mem_toOpenPartialHomeomorph_source,rfl⟩
    have hg := hf'.of_comp_left (h₄.mono h₃.image_subset)
      (fun y hy => (hπ _).continuousAt.comp (h₁.continuousAt hy))
    rw [← h₂]
    exact hg.of_comp_right h₁
  · intro h
    have hg := h₄.comp (h.comp h₁ (by
      rintro _ rfl
      exact a.left_inv ha)) h₃
    obtain ⟨e,hs,he⟩ := hg _ (mem_singleton _)
    have hfe : ⇑e = f := he.symm
    rw [← hfe] at hf ⊢
    exact analytic_local_homeomorph_regular e hs hf

variable [T2Space M] [CompactSpace M] [T2Space S]

/-- A subset of the target is evenly covered at every point if and only
if it contains no critical values. -/
theorem curve_covering_iff (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (U : Set S) :
    IsCoveringMapOn π U ↔ ∀ x : M, π x ∈ U → mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0 := by
  constructor
  · intro h x hx
    exact (unramified_iff_local hπ x).mpr
      (h.isLocalHomeomorphOn.mono (singleton_subset_iff.mpr hx))
  · intro h
    exact IsCoveringMapOn.of_isLocalHomeomorphOn hπ.continuous
      (fun x hx => (unramified_iff_local hπ x).mp (h x hx) x (mem_singleton _))

theorem curve_unramified_iff_covering (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) :
    (∀ x : M, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔ IsCoveringMap π := by
  simp only [isCoveringMap_iff_isCoveringMapOn_univ, curve_covering_iff hπ, mem_univ,
    forall_const]

end NonlinearBKNMorphism.Subexamples.MultiSection
