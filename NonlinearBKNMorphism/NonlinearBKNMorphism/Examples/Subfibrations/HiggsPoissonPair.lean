import NonlinearBKNMorphism.Examples.Subfibrations.HiggsCauchyGreen
import NonlinearBKNMorphism.Geometry.HodgeVariation.CanonicalPoisson

/-!
# One obstruction for simultaneous Poisson primitives

Local Cauchy–Green primitives of a density differ by harmonic germs.
The disk replacement theorem of the first paper corrects two such families
simultaneously under one linear condition on their coefficients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking CurveTensor
open scoped Topology ContDiff ContinuousMap

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    {F G : ι → ℂ → ℝ}

theorem Density.scale (hf : E.Density F) (r : ℝ) : E.Density (r • F) where
  smooth i z hz := (contDiffAt_const (c := r)).smul (hf.smooth _ _ hz)
  change i j x hi hj := by
    simp only [Pi.smul_apply,smul_eq_mul,hf.change i j x hi hj]
    ring

namespace Centers

variable [ChartedSpace ℂ S] (c : E.Centers)

include c in
theorem atlas_analytic : ComplexAtlas S := by
  intro i j x
  rw [c.eq_chart,c.eq_chart]
  exact E.analytic _ _ _

private theorem correction_at {p v : S → ℝ} {x : S} (hd : E.Density F)
    (hp : E.SolvesAt F p x) (he : HarmonicGerm x (fun y => p y + v y))
    (c : E.Centers) : E.SolvesAt F (-v) x := by
  obtain ⟨f,hf,hg⟩ := he
  rw [c.eq_chart] at hf hg
  let i := c.idx x
  let e := E.e i
  have hi : x ∈ e.source := c.mem x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hi] using (e.continuousAt_symm (e.map_source hi)).tendsto
  let q := fun z => (f z).re
  have hv : (-v) ∘ e.symm =ᶠ[𝓝 (e x)] (p ∘ e.symm - q) := by
    filter_upwards [ht.eventually hg,e.open_target.mem_nhds (e.map_source hi)] with z hz hz'
    change p (e.symm z) + v (e.symm z) = (f (e (e.symm z))).re at hz
    rw [e.right_inv hz'] at hz
    change -v _ = p _ - (f z).re
    linarith
  have hs : ContDiffAt ℝ ∞ q (e x) :=
    reCLM.contDiff.contDiffAt.comp _ (hf.contDiffAt.restrict_scalars ℝ)
  have hh : HarmonicAt q (e x) := hf.harmonicAt.comp_CLM reCLM
  obtain ⟨ha,hb⟩ := hp i hi
  apply hd.solves_of_chart hi ((ha.sub hs).congr_of_eventuallyEq hv)
  rw [(laplacian_congr_nhds hv).eq_of_nhds,
    (ha.of_le (m := 2) (by simp)).laplacian_sub hh.1,hh.2.eq_of_nhds,Pi.zero_apply,sub_zero]
  exact hb

variable [T2Space S] [CompactSpace S] [ConnectedSpace S]

include c in
theorem obstruction (hf : E.Density F) (hg : E.Density G) :
    ∃ d : ℝ × ℝ →ₗ[ℝ] ℝ, ∀ a : ℝ × ℝ, d a = 0 →
      ∃ v : S → ℝ, ∀ x, E.SolvesAt (a.1 • F + a.2 • G) v x := by
  choose p hp using hf.local_solution
  choose q hq using hg.local_solution
  let U (i : S) := interior {x | E.SolvesAt F (p i) x ∧ E.SolvesAt G (q i) x}
  have hU (i) : i ∈ U i := mem_interior_iff_mem_nhds.mpr ((hp i).and (hq i))
  let P (i : S) : ℝ × ℝ →ₗ[ℝ] C(S,ℝ) :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (p i) + (LinearMap.snd ℝ ℝ ℝ).smulRight (q i)
  let H (a : ℝ × ℝ) := a.1 • F + a.2 • G
  have he (i : S) (x : S) (hx : x ∈ U i) (a : ℝ × ℝ) :
      ∀ᶠ y in 𝓝 x, E.SolvesAt (H a) (P i a) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact hy.1.linear hy.2 a.1 a.2
  have hy (a : ℝ × ℝ) (i j x : S) (hi : x ∈ U i) (hj : x ∈ U j) :
      HarmonicGerm x (fun y => P i a y - P j a y) := by
    unfold HarmonicGerm
    rw [c.eq_chart]
    exact harmonic_difference (he i x hi a) (he j x hj a) (c.mem x)
  obtain ⟨d,hd⟩ := real_correction (c.atlas_analytic) U (fun _ => isOpen_interior)
    (fun x => ⟨x,hU x⟩) P hy
  refine ⟨d,?_⟩
  intro a ha
  obtain ⟨v,hv⟩ := hd a ha
  refine ⟨-(v : S → ℝ),?_⟩
  intro x
  exact correction_at ((hf.scale _).add (hg.scale _)) (he x x (hU x) a).self_of_nhds
    (hv x x (hU x)) c

end Centers
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
