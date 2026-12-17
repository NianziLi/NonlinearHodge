import ComplexFiberBundle.Geometry.Energy.HiggsPairingDensity
import ComplexFiberBundle.Geometry.Energy.QuadraticHiggsIntegralVariation
import ComplexFiberBundle.Geometry.Energy.CurvePartition
import ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Manifold ContDiff Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section Weighted
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

/-- A common smooth partition for scalar integration, Stokes and the
Beltrami functional. -/
structure Partition (j : CurveAtlas X ι) extends Windows j where
  smooth : ∀ x i z, z ∈ (j.e i).target →
    ContDiffAt ℝ ∞ (fun w => (win x).f ((j.e i).symm w)) z

theorem partition_exists [T2Space X] [CompactSpace X] (j : CurveAtlas X ι) :
    Nonempty (Partition j) := by
  classical
  choose idx inside using j.cover
  let b := fun x => Classical.choice (HiggsJets.cut_exists j x (j.e (idx x)).source
    ((j.e (idx x)).open_source.mem_nhds (inside x)))
  have smooth (x : X) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (fun w => (b x).f ((j.e i).symm w) ^ 2) z := by
    have h := (b x).smooth ((j.e i).symm z) i ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at h
    exact h.pow 2
  let w : (x : X) → Window j x := fun x =>
    { idx := idx x
      K := tsupport (b x).f
      f := fun y => (b x).f y ^ 2
      compact := (isClosed_tsupport _).isCompact
      inside := by
        intro y hy
        by_contra h
        exact (notMem_tsupport_iff_eventuallyEq.mpr ((b x).small y h)) hy
      smooth := fun i z hz => (smooth x i z hz).of_le (by simp)
      nn := fun y => sq_nonneg _
      off := fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy]; simp
      center := by rw [(b x).core.self_of_nhds]; norm_num }
  let U := fun x => {y | 0 < (w x).f y}
  have ho : ∀ x, IsOpen (U x) := fun x => isOpen_lt continuous_const (w x).continuous
  have hc : Set.univ ⊆ ⋃ x, U x := fun x _ => Set.mem_iUnion.mpr ⟨x,(w x).center⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨⟨⟨w, s, ?_⟩,smooth⟩⟩
  intro x
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨ham, hp⟩ := Set.mem_iUnion.mp ha
  exact ⟨a,ham,hp⟩

namespace Partition
variable (P : Partition j)

theorem smoothWeight (a : X) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun w => P.weight a ((j.e i).symm w)) z := by
  have h (s : Finset X) : ContDiffAt ℝ ∞
      (fun y => ∑ x ∈ s, (P.win x).f ((j.e i).symm y)) z := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiffAt_const (𝕜 := ℝ) (n := ∞) (c := (0 : ℝ)) (x := z))
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (P.smooth a i z hz).add ih
  exact (P.smooth a i z hz).div (h P.patches) (P.mass_pos _).ne'

def piece (a : X) : Cut j where
  i := (P.win a).idx
  K := (P.win a).K
  compact := (P.win a).compact
  inside := (P.win a).inside
  w := P.weight a
  nonneg x := div_nonneg ((P.win a).nn x) (P.mass_pos x).le
  vanish := P.weight_off a
  smooth := P.smoothWeight a

def atlas : AtlasPartition j ↥P.patches where
  p a := P.piece a.val
  locallyFinite x := ⟨univ,Finset.univ,isOpen_univ,mem_univ x,
    fun _ _ a h => False.elim (h (Finset.mem_univ a))⟩
  total x := by
    rw [tsum_fintype]
    change (∑ a ∈ P.patches.attach, P.weight a.val x) = 1
    rw [Finset.sum_attach P.patches (fun a => P.weight a x)]
    exact P.weight_sum x

def support (a : X) := (j.e (P.win a).idx) '' (P.win a).K

theorem compact (a : X) : IsCompact (P.support a) :=
  (P.win a).compact.image_of_continuousOn
    ((j.e (P.win a).idx).continuousOn.mono (P.win a).inside)

theorem inside (a : X) : P.support a ⊆ (j.e (P.win a).idx).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (j.e (P.win a).idx).map_source ((P.win a).inside hx)

def wt (a : X) (z : ℂ) := P.weight a ((j.e (P.win a).idx).symm z)

theorem off (a : X) (z : ℂ) (hz : z ∈ (j.e (P.win a).idx).target)
    (ho : z ∉ P.support a) : P.wt a z = 0 :=
  P.weight_off a _ (fun h => ho ⟨_,h,(j.e (P.win a).idx).right_inv hz⟩)

def integral (f : ι → ℂ → ℝ) : ℝ :=
  ∑ a ∈ P.patches, ∫ z in P.support a, P.wt a z * f (P.win a).idx z


theorem stokes [T2Space X] (pr : ScalarOneForm j) :
    P.integral pr.divergence = 0 := by
  rw [← P.toWindows.total_zero pr]
  unfold integral Windows.total
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_indicator (P.compact a).measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ P.support a
  · rw [Set.indicator_of_mem hz, P.term_on pr a _ z (P.inside a hz)]
    rfl
  · rw [Set.indicator_of_notMem hz]
    by_cases ht : z ∈ (j.e (P.win a).idx).target
    · rw [P.term_on pr a _ z ht]
      exact (show 0 = P.wt a z * _ by rw [P.off a z ht hz,zero_mul])
    · exact (P.term_off pr a _ z ht).symm

theorem integrable (f : ι → ℂ → ℝ)
    (hf : ∀ i z, z ∈ (j.e i).target → ContinuousAt (f i) z) (a : X) :
    IntegrableOn (fun z => P.wt a z * f (P.win a).idx z) (P.support a) := by
  refine ContinuousOn.integrableOn_compact (P.compact a) ?_
  intro z hz
  exact (((P.smoothWeight a _ z (P.inside a hz)).continuousAt).mul
    (hf _ _ (P.inside a hz))).continuousWithinAt

theorem local_eq (m : BeltramiRep j) (q : quadratic j) (a : X) :
    localIntegral (P.piece a) m q =
      ∫ z in P.support a, (P.wt a z : ℂ) *
        (q.val (P.win a).idx z * m.v (P.win a).idx z) := by
  let i := (P.win a).idx
  let f := fun z => (P.wt a z : ℂ) * (q.val i z * m.v i z)
  change (∫ z in (j.e i).target, f z) = _
  rw [← integral_indicator (j.e i).open_target.measurableSet,
    ← integral_indicator (P.compact a).measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ P.support a
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (P.inside a hz)]
  · rw [Set.indicator_of_notMem hz]
    by_cases ht : z ∈ (j.e i).target
    · rw [Set.indicator_of_mem ht]
      simp [f,P.off a z ht hz]
    · exact Set.indicator_of_notMem ht f

theorem coefficient [CompactSpace X] [T2Space X] (m : BeltramiRep j)
    (q : quadratic j) :
    P.integral (fun i z => ((-2 * Complex.I) * (q.val i z * m.v i z)).re) =
      (functional (classOf m) q).re := by
  have he := (coordinateIndependenceAndDescent.{_,_,_,0,0} (classOf m) m rfl).1 m rfl _ P.atlas q
  rw [← he,chartIntegral,tsum_fintype,Finset.mul_sum,Complex.re_sum]
  change _ = ∑ a ∈ P.patches.attach,
    (-2 * Complex.I * localIntegral (P.piece a.val) m q).re
  rw [Finset.sum_attach P.patches (fun a =>
    (-2 * Complex.I * localIntegral (P.piece a) m q).re)]
  apply Finset.sum_congr rfl
  intro a _
  rw [P.local_eq, ← integral_const_mul]
  change _ = Complex.reCLM _
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM]
  · apply setIntegral_congr_fun (P.compact a).measurableSet
    intro z _
    change _ = Complex.re _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_im]
    ring
  · refine ContinuousOn.integrableOn_compact (P.compact a) ?_
    intro z hz
    have ht := P.inside a hz
    exact (continuousAt_const.mul
      (((P.smoothWeight a _ z ht).continuousAt.ofReal).mul
        ((q.property.2.1 _ _ ht).continuousAt.mul (m.smooth _ _ ht).continuousAt))).continuousWithinAt


def slope (f : ℝ × ℂ → ℝ) (p : ℝ × ℂ) := fderiv ℝ f p (1,0)

theorem slope_deriv {f : ℝ × ℂ → ℝ} {t : ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 1 f (t,z)) :
    HasDerivAt (fun r => f (r,z)) (slope f (t,z)) t := by
  have hd : HasDerivAt (fun r : ℝ => (r,z)) ((1 : ℝ),(0 : ℂ)) t := by
    simpa using ((hasDerivAt_id' t).hasFDerivAt.prodMk
      (hasDerivAt_const t z).hasFDerivAt).hasDerivAt
  exact (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd

theorem cell_deriv {U : Set ℝ} {D : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hk : IsCompact D) {f : ℝ × ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ p ∈ U ×ˢ D, ContDiffAt ℝ 1 f p)
    (hg : ∀ z ∈ D, HasDerivAt (fun t => f (t,z)) (g z) 0) :
    HasDerivAt (fun t => ∫ z in D, f (t,z)) (∫ z in D, g z) 0 := by
  have hD : ContinuousOn (slope f) (U ×ˢ D) := by
    intro p hp
    have hv : ContinuousAt (fun _ : ℝ × ℂ => ((1 : ℝ),(0 : ℂ))) p := continuousAt_const
    exact (((hf _ hp).continuousAt_fderiv (by simp)).clm_apply hv).continuousWithinAt
  have hInt (L : ℝ × ℂ → ℝ) (hL : ContinuousOn L (U ×ˢ D)) (t : ℝ) (ht : t ∈ U) :
      Integrable (fun z => L (t,z)) (volume.restrict D) := by
    have hn : Continuous (fun z : ℂ => (t,z)) := continuous_const.prodMk continuous_id
    exact (hL.comp hn.continuousOn (fun z hz => ⟨ht,hz⟩)).integrableOn_compact hk
  have hF : ContinuousOn f (U ×ˢ D) :=
    fun _ hp => (hf _ hp).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  have hprod : closedBall (0 : ℝ) r ×ˢ D ⊆ U ×ˢ D := fun _ h => ⟨hsub h.1, h.2⟩
  obtain ⟨c,hc⟩ := ((isCompact_closedBall (0 : ℝ) r).prod hk).exists_bound_of_continuousOn
    (hD.mono hprod)
  have hb : Integrable (fun _ : ℂ => c) (volume.restrict D) :=
    continuousOn_const.integrableOn_compact hk
  have he : (∫ z in D, g z) = (∫ z in D, slope f (0,z)) := by
    refine setIntegral_congr_fun hk.measurableSet ?_
    exact fun z hz => (hg z hz).unique (slope_deriv (hf _ ⟨h0,hz⟩))
  rw [he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict D) (F := fun t z => f (t,z))
    (F' := fun t z => slope f (t,z)) (bound := fun _ => c)
    (Metric.closedBall_mem_nhds (0 : ℝ) hr)
    (eventually_of_mem (hU.mem_nhds h0) (fun t ht =>
      (hInt f hF t ht).aestronglyMeasurable))
    (hInt f hF 0 h0) (hInt _ hD 0 h0).aestronglyMeasurable ?_ hb ?_).2
  · exact (ae_restrict_mem hk.measurableSet).mono fun z hz t ht => hc (t,z) ⟨ht,hz⟩
  · exact (ae_restrict_mem hk.measurableSet).mono fun z hz t ht =>
      slope_deriv (hf _ ⟨hsub ht,hz⟩)

theorem deriv {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    {f : ι → ℝ × ℂ → ℝ} {g : ι → ℂ → ℝ}
    (hf : ∀ i p, p ∈ U ×ˢ (j.e i).target → ContDiffAt ℝ 1 (f i) p)
    (hg : ∀ i z, z ∈ (j.e i).target → HasDerivAt (fun t => f i (t,z)) (g i z) 0) :
    HasDerivAt (fun t => P.integral (fun i z => f i (t,z))) (P.integral g) 0 := by
  have h (a : X) :
      HasDerivAt (fun t => ∫ z in P.support a, P.wt a z * f (P.win a).idx (t,z))
        (∫ z in P.support a, P.wt a z * g (P.win a).idx z) 0 := by
    refine cell_deriv hU h0 (P.compact a)
      (f := fun p => P.wt a p.2 * f (P.win a).idx p)
      (g := fun z => P.wt a z * g (P.win a).idx z) ?_ ?_
    · intro p hp
      have ht := P.inside a hp.2
      have hw : ContDiffAt ℝ 1 (P.wt a) p.2 := (P.smoothWeight a _ p.2 ht).of_le (by simp)
      exact (hw.comp p contDiffAt_snd).mul (hf _ _ ⟨hp.1,ht⟩)
    · exact fun z hz => (hg _ _ (P.inside a hz)).const_mul (P.wt a z)
  unfold integral
  classical
  induction P.patches using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end Partition
end Weighted
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
