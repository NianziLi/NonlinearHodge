import ComplexFiberBundle.Geometry.HodgeVariation.IsotropicPeriods
import ComplexFiberBundle.Geometry.HodgeVariation.ScalarEnergy

noncomputable section

open Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.WeilCriterion

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    (e : CurveFrames O J)
    {f g : ι → S → ℂ} {x y : ι → ι → ℂ}
    (disc : ∀ i, ∃ R, (e.chart i).target = Metric.ball 0 R)
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))

variable (cov : ∀ s, ∃ i, s ∈ O i)
    (hg : ∀ i, MDifferentiableOn IC IC (g i) (O i)) (hy : HasJumps O g y)

include cov in
private def atlasOfFrames : CurveAtlas S ι where
  e := e.chart
  cover s := by
    obtain ⟨i,hi⟩ := cov s
    exact ⟨i,e.mem hi⟩
  compatible i j s hi hj := by
    rw [e.source] at hi hj
    exact e.in_chart hi ((e.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds hj))

private theorem inCoord (i : ι) (h : MDifferentiableOn IC IC (g i) (O i)) :
    DifferentiableOn ℂ (g i ∘ (e.chart i).symm) (e.chart i).target := by
  intro z hz
  have hm := (e.chart i).map_target hz
  rw [e.source] at hm
  have hd := e.in_chart hm (h.mdifferentiableAt ((O i).isOpen.mem_nhds hm))
  rw [(e.chart i).right_inv hz] at hd
  exact hd.differentiableWithinAt

include disc conn cov hg hy in
private theorem holomorphic_adjustment [CompactSpace S] [T2Space S]
    (hxy : CupExact O (fun i j => conj (y i j)) y) :
    ∃ (u : ι → S → ℂ), (∀ i, MDifferentiableOn IC IC (u i) (O i)) ∧
      ∀ i j, ∃ c : ℂ, ∀ s, s ∈ O i → s ∈ O j →
        u j s - u i s - conj (y i j) * g i s = c := by
  obtain ⟨b,hb⟩ := hxy
  let z := fun i j s => conj (y i j) * g i s + b i j
  have hol (i j : ι) : MDifferentiableOn IC IC (z i j) (O i ∩ O j) := by
    intro s hs
    have hd := (hg i).mdifferentiableAt ((O i).isOpen.mem_nhds hs.1)
    exact ((hd.const_smul (conj (y i j))).add
      (mdifferentiableAt_const (c := b i j))).mdifferentiableWithinAt
  have add (i j k : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
      z i j s + z j k s = z i k s := by
    dsimp [z]
    rw [hb i j k s hi hj hk]
    dsimp only
    rw [← hy i j s hi hj, ← hy j k s hj hk, ← hy i k s hi hk]
    simp only [map_sub]
    ring
  obtain ⟨u,c,hu,hc⟩ := hodgeDiscProjection e cov disc conn z hol add
  refine ⟨u,hu,fun i j => ⟨b i j - c i j,?_⟩⟩
  intro s hi hj
  have h := hc i j s hi hj
  dsimp [z] at h
  linear_combination -h

private def coeff (g u : ι → S → ℂ) (i : ι) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ (e.chart i).target then
    conj (g i ((e.chart i).symm z)) * deriv (g i ∘ (e.chart i).symm) z -
      deriv (u i ∘ (e.chart i).symm) z else 0

private lemma coeff_on (g u : ι → S → ℂ) {i : ι} {s : S} (hi : s ∈ O i) :
    coeff e g u i (e.chart i s) = conj (g i s) * e.D i (g i) s 1 - e.D i (u i) s 1 := by
  rw [coeff,ite_eq_left ((e.chart i).map_source (e.mem hi)),(e.chart i).left_inv (e.mem hi)]
  rfl

include hg in
private lemma coeff_energy {u : ι → S → ℂ}
    (hu : ∀ i, MDifferentiableOn IC IC (u i) (O i)) (i : ι) (z : ℂ)
    (hz : z ∈ (e.chart i).target) :
    ContDiffAt ℝ 1 (coeff e g u i) z ∧
      (dbar (coeff e g u i) z).re = ‖deriv (g i ∘ (e.chart i).symm) z‖ ^ 2 := by
  let a := fun w => conj (g i ((e.chart i).symm w)) * deriv (g i ∘ (e.chart i).symm) w -
      deriv (u i ∘ (e.chart i).symm) w
  have he : coeff e g u i =ᶠ[𝓝 z] a := by
    filter_upwards [(e.chart i).open_target.mem_nhds hz] with w hw
    rw [coeff, ite_eq_left hw]
  have h := scalar_energy (e.chart i).open_target (inCoord e i (hg i)) (inCoord e i (hu i)) hz
  exact ⟨h.1.congr_of_eventuallyEq he,(congrArg Complex.re (dbar_congr he)).trans h.2⟩

include hg hy in
private lemma coeff_change {u : ι → S → ℂ}
    (hu : ∀ i, MDifferentiableOn IC IC (u i) (O i))
    (hh : ∀ i j, ∃ c : ℂ, ∀ s, s ∈ O i → s ∈ O j →
        u j s - u i s - conj (y i j) * g i s = c)
    {i j : ι} {s : S} (hi : s ∈ O i) (hj : s ∈ O j) :
    coeff e g u i (e.chart i s) = J i j s 1 * coeff e g u j (e.chart j s) := by
  obtain ⟨c,hc⟩ := hh i j
  have h₁ := (O i).isOpen.mem_nhds hi
  have h₂ := (O j).isOpen.mem_nhds hj
  have hn := (e.chart i).continuousOn_symm.continuousAt
    ((e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi)))
  have hO : (O i : Set S) ∩ O j ∈ 𝓝 ((e.chart i).symm (e.chart i s)) := by
    rw [(e.chart i).left_inv (e.mem hi)]
    exact inter_mem h₁ h₂
  have ha : (fun t => u j t - u i t - conj (y i j) * g i t) ∘ (e.chart i).symm
      =ᶠ[𝓝 (e.chart i s)] fun _ => c := by
    filter_upwards [hn hO] with z hz
    exact hc _ hz.1 hz.2
  have h := overlap_derivative e hi hj ((hu i).mdifferentiableAt h₁)
    ((hu j).mdifferentiableAt h₂) ((hg i).mdifferentiableAt h₁) (conj (y i j))
  rw [show e.D i (fun t => u j t - u i t - conj (y i j) * g i t) s 1 = 0 from
    ha.deriv_eq.trans (deriv_const _ _)] at h
  rw [coeff_on e g u hi,coeff_on e g u hj,mul_sub,mul_left_comm (J i j s 1),
    jump_derivative e hi hj hg hy]
  rw [← hy i j s hi hj,map_sub] at h
  linear_combination -h

include cov disc conn hg hy in
/-- Vanishing of the mixed cup cocycle forces all holomorphic
potentials to be constant. The Stokes argument is pointwise after
the sign of the divergence has been verified. -/
theorem constant_of_cupExact_conj [T2Space S] [CompactSpace S]
    (hxy : CupExact O (fun i j => conj (y i j)) y) :
    ∀ i, ∃ c : ℂ, ∀ s ∈ O i, g i s = c := by
  obtain ⟨u,hu,hh⟩ := holomorphic_adjustment e disc conn cov hg hy hxy
  let j := atlasOfFrames e cov
  let form : ScalarOneForm j :=
    { coeff := coeff e g u
      off := fun i z hz => by
        change z ∉ (e.chart i).target at hz
        rw [coeff, ite_eq_right hz]
      smooth := fun i z hz => (coeff_energy e hg hu i z hz).1
      glue := by
        intro i k s hi hk
        change s ∈ (e.chart i).source at hi
        change s ∈ (e.chart k).source at hk
        rw [e.source] at hi hk
        have h := coeff_change e hg hy hu hh hi hk
        rw [e.change i k s hi hk] at h
        exact h }
  have eq (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      form.divergence i z = ‖deriv (g i ∘ (e.chart i).symm) z‖ ^ 2 :=
    (coeff_energy e hg hu i z hz).2
  have hn (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : 0 ≤ form.divergence i z :=
    (eq i z hz).symm ▸ sq_nonneg _
  intro i
  have hzero (s : S) (hi : s ∈ O i) (_ : s ∈ O i) : e.D i (g i) s = 0 := by
    have hz := (e.chart i).map_source (e.mem hi)
    have h := form.divergence_eq_zero hn i (e.chart i s) hz
    rw [eq i _ hz] at h
    exact ContinuousLinearMap.ext_ring (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  obtain ⟨c,hc⟩ := e.overlap_constant i i (conn i i) (g i)
    (fun _ h _ => (hg i).mdifferentiableAt ((O i).isOpen.mem_nhds h)) hzero
  exact ⟨c,fun s hi => hc s hi hi⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
