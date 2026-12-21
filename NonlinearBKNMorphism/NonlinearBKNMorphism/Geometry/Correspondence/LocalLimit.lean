import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Gluing continuous local limits in L¹

On overlaps the triangle inequality gives equality almost everywhere,
and positivity on open sets upgrades this to pointwise equality.
The global error is controlled by a finite sum of local errors.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {g : ℕ → X → ℂ} {l : Filter ℕ} [l.NeBot]

private theorem agree_on_interiors (hg : ∀ n, Continuous (g n))
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    {f f' : X → ℂ} (hf : ContinuousOn f K) (hf' : ContinuousOn f' L)
    (ht : Tendsto (fun n => ∫ y in K, ‖g n y - f y‖ ∂μ) l (𝓝 0))
    (ht' : Tendsto (fun n => ∫ y in L, ‖g n y - f' y‖ ∂μ) l (𝓝 0)) :
    EqOn f f' (interior K ∩ interior L) := by
  let U := interior K ∩ interior L
  have hU : IsOpen U := isOpen_interior.inter isOpen_interior
  have hUK : U ⊆ K := inter_subset_left.trans interior_subset
  have hUL : U ⊆ L := inter_subset_right.trans interior_subset
  have hi : IntegrableOn (fun y => ‖f y - f' y‖) U μ :=
    (((hf.integrableOn_compact hK).mono_set hUK).sub
      ((hf'.integrableOn_compact hL).mono_set hUL)).norm
  have hzero : (∫ y in U, ‖f y - f' y‖ ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => norm_nonneg _)
    have ht₀ : Tendsto (fun n => (∫ y in K, ‖g n y - f y‖ ∂μ) +
        ∫ y in L, ‖g n y - f' y‖ ∂μ) l (𝓝 0) := by simpa using ht.add ht'
    refine ge_of_tendsto' ht₀ fun n => ?_
    have ha : IntegrableOn (fun y => ‖g n y - f y‖) K μ :=
      ((hg n).continuousOn.sub hf).norm.integrableOn_compact (μ := μ) hK
    have hb : IntegrableOn (fun y => ‖g n y - f' y‖) L μ :=
      ((hg n).continuousOn.sub hf').norm.integrableOn_compact (μ := μ) hL
    refine le_trans ?_ (add_le_add
      (setIntegral_mono_set ha (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ => @hUK _))
      (setIntegral_mono_set hb (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ => @hUL _)))
    rw [← integral_add (ha.mono_set hUK) (hb.mono_set hUL)]
    refine integral_mono hi ((ha.mono_set hUK).add (hb.mono_set hUL)) fun y => ?_
    simpa only [dist_eq_norm,norm_sub_rev (f y) (g n y)] using dist_triangle (f y) (g n y) (f' y)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi).mp hzero
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hU (hf.mono hUK) (hf'.mono hUL)
  filter_upwards [hae] with y hy
  exact sub_eq_zero.mp (norm_eq_zero.mp hy)

/-- Continuous local L¹ limits glue, together with any property of their germs. -/
theorem local_limit [CompactSpace X] (P : X → (X → ℂ) → Prop)
    (hP : ∀ x f f', f =ᶠ[𝓝 x] f' → P x f → P x f')
    (hg : ∀ n, Continuous (g n))
    (h : ∀ x, ∃ K ∈ 𝓝 x, IsCompact K ∧ ∃ f : X → ℂ, ContinuousOn f K ∧
      Tendsto (fun n => ∫ y in K, ‖g n y - f y‖ ∂μ) l (𝓝 0) ∧ P x f) :
    ∃ f : X → ℂ, Continuous f ∧
      Tendsto (fun n => ∫ y, ‖g n y - f y‖ ∂μ) l (𝓝 0) ∧ ∀ x, P x f := by
  classical
  choose K hK hc f hf ht hp using h
  let F : X → ℂ := fun x => f x x
  have hx (x : X) : x ∈ interior (K x) := mem_interior_iff_mem_nhds.mpr (hK x)
  have he (x : X) : EqOn (f x) F (interior (K x)) := fun y hy =>
    agree_on_interiors hg (hc x) (hc y) (hf x) (hf y) (ht x) (ht y) ⟨hy,hx y⟩
  have hE (x : X) : f x =ᶠ[𝓝 x] F :=
    (isOpen_interior.eventually_mem (hx x)).mono (fun _ hy => he x hy)
  have hF : Continuous F :=
    continuous_iff_continuousAt.mpr fun x => ((hf x).continuousAt (hK x)).congr (hE x)
  refine ⟨F,hF,?_,fun x => hP x _ _ (hE x) (hp x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior) fun x _ => mem_iUnion.mpr ⟨x,hx x⟩
  have hsum : Tendsto (fun n => ∑ x ∈ s, ∫ y in K x, ‖g n y - f x y‖ ∂μ) l (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun x _ => ht x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
  let d (x : X) := (K x).indicator (fun y => ‖g n y - f x y‖)
  have hd (x : X) : Integrable (d x) μ :=
    (integrable_indicator_iff (hc x).measurableSet).mpr
      (((hg n).continuousOn.sub (hf x)).norm.integrableOn_compact (hc x))
  have hd₀ (x y : X) : 0 ≤ d x y := indicator_nonneg (fun _ _ => norm_nonneg _) _
  calc
    _ ≤ ∫ y, ∑ x ∈ s, d x y ∂μ := by
      refine integral_mono (((hg n).sub hF).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_finsetSum _ fun x _ => hd x) ?_
      intro y
      obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
      refine le_trans ?_ (Finset.single_le_sum (f := fun x => d x y) (fun x _ => hd₀ x y) hx)
      simp only [d,indicator_of_mem (interior_subset hy),he x hy,le_refl]
    _ = _ := by
      rw [integral_finsetSum _ fun x _ => hd x]
      exact Finset.sum_congr rfl fun x _ => integral_indicator (hc x).measurableSet

end NonlinearBKNMorphism.ProjectiveMonodromy
