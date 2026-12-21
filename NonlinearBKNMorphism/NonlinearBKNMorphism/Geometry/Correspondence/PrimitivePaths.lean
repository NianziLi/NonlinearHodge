import Mathlib

/-!
Local smooth paths in a minimum set. Linear subspace coordinates supply
the paths by straight segments, and a function with vanishing differential
on the set is constant along them.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.Primitive

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]

/-- Local paths may be taken in any prescribed ambient neighborhood. -/
def LocalPaths (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (M : Set X) : Prop :=
  ∀ x ∈ M, ∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝[M] x, ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧
    MapsTo c (Icc 0 1) (U ∩ M) ∧ ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c (Icc 0 1)

variable {M : Set X}

/-- A local linear model produces paths without imposing global manifold
structure on the subset. -/
theorem localPaths_of_coordinates [IsManifold 𝓘(ℝ,E) ∞ X]
    (h : ∀ x ∈ M, ∃ e : OpenPartialHomeomorph X E, x ∈ e.source ∧
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm (e x) ∧
      ∃ S : Submodule ℝ E, ∀ᶠ y in 𝓝 x, y ∈ M ↔ e y ∈ S) :
    LocalPaths E M := by
  intro x hx U hU
  obtain ⟨e,he,hd,S,hS⟩ := h x hx
  obtain ⟨V,hV,hc⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hd
  have hback : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt,e.left_inv he] using e.symm.continuousAt (e.map_source he)
  have hW : ∀ᶠ z in 𝓝 (e x), z ∈ V ∧ z ∈ e.target ∧ e.symm z ∈ U ∧
      (e.symm z ∈ M ↔ e (e.symm z) ∈ S) :=
    (eventually_mem_set.mpr hV).and ((e.open_target.eventually_mem (e.map_source he)).and
      (hback.eventually ((eventually_mem_set.mpr hU).and hS)))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hW
  have hB := Metric.ball_mem_nhds (e x) hr
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hS,e.open_source.eventually_mem he,
    (e.continuousAt he).preimage_mem_nhds hB] with y hy hy' hby hm
  let γ (t : ℝ) := (1 - t) • e x + t • e y
  have hγ (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ Metric.ball (e x) r :=
    convex_ball (e x) r (Metric.mem_ball_self hr) hby (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  refine ⟨e.symm ∘ γ,by simp [γ,e.left_inv he],by simp [γ,e.left_inv hy'],?_,?_⟩
  · intro t ht
    obtain ⟨_,ht',hu,hm'⟩ := hs (hγ t ht)
    refine ⟨hu,hm'.mpr ?_⟩
    rw [e.right_inv ht']
    exact S.add_mem (S.smul_mem _ (hS.self_of_nhds.mp hx)) (S.smul_mem _ (hy.mp hm))
  · have hγ' : ContDiff ℝ 1 γ := by unfold γ; fun_prop
    exact hc.comp hγ'.contMDiff.contMDiffOn (fun t ht => (hs (hγ t ht)).1)

/-- A function whose full differential vanishes on the subset is locally
constant there. It only needs to be defined smoothly near the point. -/
theorem LocalPaths.constant (hp : LocalPaths E M) {x : X} (hx : x ∈ M)
    {g : X → ℝ} (hg : ∀ᶠ y in 𝓝 x, y ∈ M → HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) g y 0) :
    ∀ᶠ y in 𝓝[M] x, g y = g x := by
  filter_upwards [hp x hx _ hg] with y hy
  obtain ⟨c,h₀,h₁,hm,hc⟩ := hy
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasFDerivWithinAt (g ∘ c) (0 : ℝ →L[ℝ] ℝ) (Icc 0 1) t := by
    have hw : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) g (c t) 0 := (hm ht).1 (hm ht).2
    have he := hw.comp_hasMFDerivWithinAt t
      ((hc t ht).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    rw [ContinuousLinearMap.zero_comp] at he
    exact he.hasFDerivWithinAt
  have he := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (C := 0) hd (fun _ _ => by simp)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [h₀,h₁,sub_eq_zero,eq_comm] using he

end NonlinearBKNMorphism.Primitive
