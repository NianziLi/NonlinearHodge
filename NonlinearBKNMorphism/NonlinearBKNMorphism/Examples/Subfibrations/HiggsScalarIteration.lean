import NonlinearBKNMorphism.Examples.Subfibrations.HiggsPoissonEstimate
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsShift
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsExponential

/-!
# Scalar iteration on a compact curve

The linear iteration for the shifted operator and the exponential iteration
both have smooth limits by the same local regularity statement.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian
open scoped Topology ContDiff ContinuousMap

def EllipticLimit : Prop :=
  ∀ {U : Set ℂ}, IsOpen U → ∀ (u : ℕ → ℂ → ℝ) (f : ℂ → ℝ) (F : ℂ × ℝ × ℝ → ℝ),
    (∀ n z, z ∈ U → ContDiffAt ℝ ∞ (u n) z) →
    (∀ z, z.1 ∈ U → ContDiffAt ℝ ∞ F z) →
    TendstoUniformlyOn u f atTop U →
    (∀ n z, z ∈ U → Δ (u (n+1)) z = F (z, u (n+1) z, u n z)) →
    ∀ z, z ∈ U → ContDiffAt ℝ ∞ f z ∧ Δ f z = F (z, f z, f z)

variable {S ι : Type*} [TopologicalSpace S] [CompactSpace S]
    {E : Bundle S ι} {Q : ι → ℂ → ℝ} {u : ℕ → C(S,ℝ)} {v : C(S,ℝ)}

private theorem converge_chart (hl : Tendsto u atTop (𝓝 v)) (i : ι) :
    TendstoUniformlyOn (fun n => u n ∘ (E.e i).symm) (v ∘ (E.e i).symm) atTop (E.e i).target := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hl) ε hε] with n hn
  intro z _
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at hn
  exact lt_of_le_of_lt ((u n - v).norm_coe_le_norm _) hn

private theorem PositiveWeight.pass_limit (hQ : E.PositiveWeight Q) (hr : EllipticLimit)
    (hl : Tendsto u atTop (𝓝 v)) (hu : ∀ n, u n ∈ E.smoothSpace)
    (G : S → ℝ → ℝ → ℝ) (g : C(S,ℝ))
    (hs : ∀ i (z : ℂ × ℝ × ℝ), z.1 ∈ (E.e i).target →
      ContDiffAt ℝ ∞ (fun y : ℂ × ℝ × ℝ => G ((E.e i).symm y.1) y.2.1 y.2.2) z)
    (hg : ∀ x, G x (v x) (v x) = g x)
    (he : ∀ n i z, z ∈ (E.e i).target →
      Δ (u (n+1) ∘ (E.e i).symm) z =
        2 * (Q i z * G ((E.e i).symm z) (u (n+1) ((E.e i).symm z)) (u n ((E.e i).symm z)))) :
    v ∈ E.smoothSpace ∧ E.WeightedEquation Q v g := by
  have e (i) := hr (E.e i).open_target (fun n => u n ∘ (E.e i).symm)
    (v ∘ (E.e i).symm) (fun y => 2 * (Q i y.1 * G ((E.e i).symm y.1) y.2.1 y.2.2))
    (fun n z hz => hu n i z hz)
    (fun z hz => contDiffAt_const.mul (((hQ.smooth i z.1 hz).comp z contDiffAt_fst).mul
      (hs i z hz))) (converge_chart (E := E) hl i) (fun n z hz => he n i z hz)
  have hv : E.SmoothFunction v := fun i z hz => (e i _ hz).1
  refine ⟨hv,hv,?_⟩
  intro i z hz
  simpa only [Function.comp_apply,hg,weighted] using (e i z hz).2

theorem PositiveWeight.linear_limit (hQ : E.PositiveWeight Q) (hr : EllipticLimit)
    (a b : ℝ) {f : C(S,ℝ)} (hf : f ∈ E.smoothSpace)
    (hu : ∀ n, u n ∈ E.smoothSpace) (hl : Tendsto u atTop (𝓝 v))
    (he : ∀ n, E.WeightedEquation Q (u (n+1)) (a • u (n+1) + b • u n + f)) :
    v ∈ E.smoothSpace ∧ E.WeightedEquation Q v ((a + b) • v + f) := by
  refine hQ.pass_limit hr hl hu (fun x s t => a * s + b * t + f x) _ ?_ ?_
    (fun n i z hz => (he n).2 i z hz)
  · intro i z hz
    exact ((contDiffAt_const.mul contDiffAt_snd.fst).add
      (contDiffAt_const.mul contDiffAt_snd.snd)).add
      ((hf i z.1 hz).comp z contDiffAt_fst)
  · intro x
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,add_mul]

theorem PositiveWeight.shifted [ConnectedSpace S] (hQ : E.PositiveWeight Q)
    (hr : EllipticLimit) (hc : E.CompactLimit Q)
    (hp : ∃ L : C(S,ℝ) →ₗ[ℝ] ℝ, Continuous L ∧ L 1 = 1 ∧
      ∀ f ∈ E.smoothSpace, L f = 0 → ∃ u ∈ E.smoothSpace, L u = 0 ∧ E.WeightedEquation Q u f) :
    ∀ a : ℝ, 0 < a → ∀ f ∈ E.smoothSpace, ∃ u ∈ E.smoothSpace, E.WeightedEquation Q u (a • u + f) := by
  obtain ⟨L,hL,h1,he⟩ := hp
  obtain ⟨C,hC,hb⟩ := hc.estimate L hL h1
  have h : ShiftData E.smoothSpace 1 L (E.WeightedEquation Q) := by
    refine ⟨E.smooth_one,h1,WeightedEquation.constant E Q,fun he hf => he.add hf,
      ⟨C,hC,?_⟩,hQ.estimate,fun a b _ _ f hf _ _ => hQ.linear_limit hr a b hf⟩
    intro f hf hz
    obtain ⟨u,hu,hz',hs⟩ := he f hf hz
    exact ⟨u,hu,hz',hs,hb u f hz' hs⟩
  exact fun _ ha _ hf => h.exists_shifted ha hf

theorem PositiveWeight.exponential [ConnectedSpace S] (hQ : E.PositiveWeight Q)
    (hr : EllipticLimit) (hc : E.CompactLimit Q)
    (hp : ∃ L : C(S,ℝ) →ₗ[ℝ] ℝ, Continuous L ∧ L 1 = 1 ∧
      ∀ f ∈ E.smoothSpace, L f = 0 → ∃ u ∈ E.smoothSpace, L u = 0 ∧ E.WeightedEquation Q u f)
    (p : C(S,ℝ)) (hp' : p ∈ E.smoothSpace) {β : ℝ} (hβ : 0 < β) :
    ∃ v, E.WeightedEquation Q v ((2 : ℝ) • expContinuous ((2 : ℝ) • (p + v)) - β • 1) := by
  have hexp (f : C(S,ℝ)) (hf : f ∈ E.smoothSpace) : expContinuous f ∈ E.smoothSpace :=
    fun i z hz => (hf i z hz).exp
  obtain ⟨a,_,w,v,hw,hl,he⟩ := exponential_iteration E.smoothSpace (E.WeightedEquation Q)
    E.smooth_one hexp (fun h k => h.sub k) hQ.estimate (hQ.shifted hr hc hp) p hp' β hβ
  let G := fun x s t => a * (s - t) + 2 * Real.exp (2 * (p x + t)) - β * 1
  refine ⟨v,(hQ.pass_limit hr hl hw G _ ?_ ?_ (fun n i z hz => (he n).2 i z hz)).2⟩
  · intro i z hz
    have h₀ := (hp' i z.1 hz).comp z (contDiffAt_fst (F := ℝ × ℝ))
    exact ((contDiffAt_const.mul (contDiffAt_snd.fst.sub contDiffAt_snd.snd)).add
      (contDiffAt_const.mul
        (contDiffAt_const.mul (h₀.add contDiffAt_snd.snd)).exp)).sub contDiffAt_const
  · intro x
    simp only [G,sub_self,mul_zero,zero_add]
    rfl

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
