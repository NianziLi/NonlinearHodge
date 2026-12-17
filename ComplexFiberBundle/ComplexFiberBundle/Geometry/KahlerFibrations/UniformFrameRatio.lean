import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductLifts
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A uniform first-order estimate on a compact intersection of two frame domains. -/
noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι κ : Type*} {X : ComplexManifold.{0}}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "Z" => Coord n

namespace UniformChart

theorem ratio_local (F : B × Y → ℂ) (s u : B) (y : Y)
    (h : ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,ℂ) ∞ F (s,y))
    (hn : F (s,y) ≠ 0) :
    ∃ M : ℝ, ∀ᶠ p : ℝ × Y in 𝓝 (0,y),
      ‖F (s + p.1 • u,p.2) / F (s,p.2) - 1‖ ≤ M * |p.1| := by
  let c := chartAt Z y
  let q : B × Z := (s,c y)
  let G : B × Z → ℂ := fun z => F (z.1,c.symm z.2)
  let r : B × Z → B × Z := fun z => (s,z.2)
  let R : B × Z → ℂ := fun z => G z / G (r z)
  have hG : ContDiffAt ℝ 1 G q := by
    have h' := (contMDiffAt_iff.mp h).2
    have hm : Set.range (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) = univ := Set.range_id
    rw [hm,contDiffWithinAt_univ] at h'
    exact h'.of_le (by simp)
  have hy : y ∈ c.source := mem_chart_source Z y
  have hr : ContDiffAt ℝ 1 r q := contDiffAt_const.prodMk contDiffAt_snd
  have hGr : G (r q) ≠ 0 := by
    change F (s,c.symm (c y)) ≠ 0
    rw [c.left_inv hy]
    exact hn
  have h' : ContDiffAt ℝ 1 G (r q) := hG
  have hd : ContDiffAt ℝ 1 R q := by
    simp only [R,div_eq_mul_inv]
    exact hG.mul ((h'.comp q hr).inv hGr)
  obtain ⟨K,A,hA,hK⟩ := hd.exists_lipschitzOnWith
  let w : ℝ × Y → B × Z := fun p => (s+p.1 • u,c p.2)
  have hw : Tendsto w (𝓝 (0,y)) (𝓝 q) := by
    have h₁ : ContinuousAt (fun p : ℝ × Y => s + p.1 • u) (0,y) := by fun_prop
    have h₂ := (c.continuousAt hy).comp (x := ((0 : ℝ),y)) continuousAt_snd
    have e : w (0,y) = q := by simp [w,q]
    rw [← e]
    exact (h₁.prodMk h₂).tendsto
  have hrw : Tendsto (r ∘ w) (𝓝 (0,y)) (𝓝 q) := hr.continuousAt.tendsto.comp hw
  have hne : ∀ᶠ p : ℝ × Y in 𝓝 (0,y), F (s,p.2) ≠ 0 :=
    by
      have hp : ContinuousAt (fun p : ℝ × Y => (s,p.2)) (0,y) :=
        continuousAt_const.prodMk continuousAt_snd
      have hf : ContinuousAt (fun p : ℝ × Y => F (s,p.2)) (0,y) :=
        by
          have haux := h.continuousAt.comp (x := ((0 : ℝ),y)) hp
          exact haux
      exact hf.eventually_ne hn
  refine ⟨K * ‖u‖,?_⟩
  filter_upwards [hw.eventually hA,hrw.eventually hA,hne,
    continuous_snd.continuousAt.eventually (c.open_source.eventually_mem hy)] with p hp hp' nz hc
  have he := hK.dist_le_mul (w p) hp (r (w p)) hp'
  have hR : R (w p) = F (s+p.1 • u,p.2) / F (s,p.2) := by
    change F (s+p.1 • u,c.symm (c p.2)) / F (s,c.symm (c p.2)) = _
    rw [c.left_inv hc]
  have h0 : R (r (w p)) = 1 := by
    change F (s,c.symm (c p.2)) / F (s,c.symm (c p.2)) = 1
    rw [c.left_inv hc,div_self nz]
  rw [hR,h0,dist_eq_norm,Prod.dist_eq] at he
  change _ ≤ (K : ℝ) * max (dist (s + p.1 • u) s) (dist (c p.2) (c p.2)) at he
  rw [dist_self,max_eq_left dist_nonneg,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,mul_comm |p.1|,← mul_assoc] at he
  exact he

theorem ratio_compact (F : B × Y → ℂ) (s u : B) (K : Set Y)
    (hc : IsCompact K)
    (h : ∀ y ∈ K, ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,ℂ) ∞ F (s,y))
    (hn : ∀ y ∈ K, F (s,y) ≠ 0) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K,
      ‖F (s + t • u,y) / F (s,y) - 1‖ ≤ M * |t| := by
  apply hc.induction_on (p := fun D => ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ D,
    ‖F (s + t • u,y) / F (s,y) - 1‖ ≤ M * |t|)
  · exact ⟨0,Eventually.of_forall (fun _ _ hy => False.elim hy)⟩
  · rintro _ _ hsub ⟨m,hm⟩
    exact ⟨m,hm.mono fun _ ht y hy => ht y (hsub hy)⟩
  · rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    filter_upwards [ha,hb] with t ht ht'
    rintro y (hy|hy)
    · exact (ht y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (ht' y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · intro y hy
    obtain ⟨m,hm⟩ := ratio_local F s u y (h y hy) (hn y hy)
    obtain ⟨A,hA,D,hD,e⟩ := mem_nhds_prod_iff.mp hm
    refine ⟨D,mem_nhdsWithin_of_mem_nhds hD,m,?_⟩
    filter_upwards [hA] with t ht
    intro z hz
    exact e (a := (t,z)) ⟨ht,hz⟩
end UniformChart
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
