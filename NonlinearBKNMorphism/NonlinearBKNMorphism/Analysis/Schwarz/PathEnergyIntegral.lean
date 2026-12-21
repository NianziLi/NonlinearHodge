import NonlinearBKNMorphism.Analysis.Schwarz.VariationStep
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The second variation of an integral on a compact time interval

Only germs at zero in the variation parameter are required. Compactness
allows both differentiations under the integral on a common neighborhood.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Manifold ContDiff Interval

namespace NonlinearBKNMorphism.Schwarz

set_option maxHeartbeats 350000

private theorem integral_deriv_at {a b x : ℝ} {U : Set ℝ} {f : ℝ → ℝ → ℝ}
    (ho : IsOpen U) (hx : x ∈ U)
    (h : ContDiffOn ℝ 1 f.uncurry (U ×ˢ [[a,b]])) :
    deriv (fun z => ∫ t in a..b, f z t) x =
      ∫ t in a..b, deriv (fun z => f z t) x := by
  have h₁ := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := f) (μ := volume) (ho.mem_nhds hx) h
  have h₂ : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (fun z => f z q.2) q.1)
      (U ×ˢ [[a,b]]) :=
    (ContDiffOn.fderiv_left (f := f) ho (n := 0) (by simpa using h)).continuousOn
  have hi : IntervalIntegrable (fun t => fderiv ℝ (fun z => f z t) x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact h₂.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)
  exact h₁.hasDerivAt.deriv.trans
    (((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).intervalIntegral_comp_comm hi).symm)

private theorem slice_deriv_continuous {U : Set ℝ} {a b x : ℝ} {f : ℝ → ℝ → ℝ}
    (ho : IsOpen U) (hx : x ∈ U)
    (h : ContDiffOn ℝ 1 f.uncurry (U ×ˢ [[a,b]])) :
    ContinuousOn (fun t => deriv (fun z => f z t) x) [[a,b]] := by
  have h₂ : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (fun z => f z q.2) q.1)
      (U ×ˢ [[a,b]]) :=
    (ContDiffOn.fderiv_left (f := f) ho (n := 0) (by simpa using h)).continuousOn
  have he : ContinuousOn (fun t => fderiv ℝ (fun z => f z t) x) [[a,b]] :=
    h₂.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)
  exact he.clm_apply (continuousOn_const (c := (1 : ℝ)))

theorem second_integral_at {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f.uncurry (0,t)) :
    ContDiffAt ℝ 2 (fun z => ∫ t in a..b, f z t) 0 ∧
    ContinuousOn (fun t => deriv (deriv (fun z => f z t)) 0) (Icc a b) ∧
    deriv (deriv (fun z => ∫ t in a..b, f z t)) 0 =
      ∫ t in a..b, deriv (deriv (fun z => f z t)) 0 := by
  have he : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t ∈ [[a,b]], ContDiffAt ℝ 2 f.uncurry (z,t) := by
    rw [uIcc_of_le hab]
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      ((h t ht).of_le (m := 2) (by simp)).eventually (by simp)
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp he
  have hs : ContDiffOn ℝ 2 f.uncurry (U ×ˢ [[a,b]]) :=
    fun p hp => (hU hp.1 _ hp.2).contDiffWithinAt
  let g := fun z t => deriv (fun x => f x t) z
  have hg : ContDiffOn ℝ 1 g.uncurry (U ×ˢ [[a,b]]) :=
    (ContDiffOn.fderiv_left (f := f) ho (n := 1) (hs.of_le (by norm_num))).clm_apply
      (contDiffOn_const (c := (1:ℝ)))
  have hz : deriv (fun z => ∫ t in a..b, f z t) =ᶠ[𝓝 0] fun z => ∫ t in a..b, g z t := by
    filter_upwards [ho.mem_nhds h0] with x hx
    exact integral_deriv_at (f := f) ho hx (hs.of_le (by simp))
  refine ⟨?_,?_,hz.deriv_eq.trans (integral_deriv_at (f := g) ho h0 hg)⟩
  · exact (ContDiffOn.parametric_intervalIntegral (n := 2) (f := f)
      (μ := volume) ho hs).contDiffAt (ho.mem_nhds h0)
  · have hh := slice_deriv_continuous (f := g) ho h0 hg
    rw [uIcc_of_le hab] at hh
    exact hh

theorem integrated_variation_trace {ι : Type*} [Fintype ι]
    {a b A : ℝ} (hab : a ≤ b) (f : ι → ℂ → ℝ → ℝ)
    (h : ∀ i t, t ∈ Icc a b → ContDiffAt ℝ ∞ (f i).uncurry (0,t))
    (ht : ∀ t ∈ Icc a b, (∑ i : ι × Bool,
      deriv (deriv (fun s => f i.1 (parameter i.2 s) t)) 0) ≤ A) :
    (∀ i : ι × Bool, ContDiffAt ℝ 2
      (fun s => ∫ t in a..b, f i.1 (parameter i.2 s) t) 0) ∧
    (∑ i : ι × Bool, deriv (deriv
      (fun s => ∫ t in a..b, f i.1 (parameter i.2 s) t)) 0) ≤ (b-a) * A := by
  let F := fun (i : ι × Bool) s t => f i.1 (parameter i.2 s) t
  have hs (i : ι × Bool) (t : ℝ) (ht : t ∈ Icc a b) :
      ContDiffAt ℝ ∞ (F i).uncurry (0,t) := by
    let G := fun x : ℝ × ℝ => (parameter i.2 x.1,x.2)
    have hp : ContDiff ℝ ∞ (parameter i.2) := by
      rcases i with ⟨i,v⟩
      cases v
      · change ContDiff ℝ ∞ (fun r : ℝ => (r:ℂ))
        exact Complex.ofRealCLM.contDiff
      · change ContDiff ℝ ∞ (fun r : ℝ => (r:ℂ) * Complex.I)
        exact Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))
    have hg : ContDiffAt ℝ ∞ G (0,t) := (hp.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    have hd : ContDiffAt ℝ ∞ (f i.1).uncurry (G (0,t)) := by
      simpa only [G,parameter_zero] using h i.1 t ht
    exact hd.comp _ hg
  have hv (i : ι × Bool) := second_integral_at hab (f := F i) (hs i)
  refine ⟨fun i => (hv i).1,?_⟩
  let g := fun i t => deriv (deriv (fun s => F i s t)) 0
  have hg (i) : ContinuousOn (g i) (Icc a b) := (hv i).2.1
  have hsum : ContinuousOn (fun t => ∑ i, g i t) (Icc a b) :=
    continuousOn_finsetSum _ (fun i _ => hg i)
  have he : (∑ i, deriv (deriv (fun s => ∫ t in a..b, F i s t)) 0) =
      ∫ t in a..b, ∑ i, g i t := by
    simp_rw [fun i => (hv i).2.2,intervalIntegral.integral_of_le hab]
    exact (integral_finsetSum _ (fun i _ =>
      ((hg i).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)).symm
  refine he.trans_le ?_
  have hi : IntervalIntegrable (fun t => ∑ i, g i t) volume a b :=
    hsum.intervalIntegrable_of_Icc hab
  have hle := intervalIntegral.integral_mono_on (g := fun _ => A) hab hi
    intervalIntegrable_const ht
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hle

end NonlinearBKNMorphism.Schwarz

