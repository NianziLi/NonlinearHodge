import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedMeasure
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts
import NonlinearBKNMorphism.Analysis.Integration.FiberColumns
import NonlinearBKNMorphism.Analysis.Integration.JacobianChange
import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration over the fibers of a proper submersion

Choose finitely many charts in which the given base coordinate is
the first projection. The charts need not have product domains. Each
summand is extended by zero after multiplication by the partition
weight. This produces smooth compactly supported functions to which
Fubini and differentiation under the integral sign apply.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}

structure SubmersionAtlas (μ : Measure X) (τ : Measure B) (ν : Measure V)
    (f : X → S) (q : OpenPartialHomeomorph S B) where
  count : ℕ
  patch : Fin count → DensityChart μ (τ.prod ν)
  forward : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (patch i).chart (patch i).chart.source
  inverse : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (patch i).chart.symm (patch i).chart.target
  jac : ∀ i, ContinuousOn (patch i).jac (patch i).chart.source
  projects : ∀ i x, x ∈ (patch i).chart.source → ((patch i).chart x).1 = q (f x)
  reads : ∀ i x, x ∈ (patch i).chart.source → ((patch i).chart x).1 ∈ q.target → f x ∈ q.source
  weight : Fin count → X → ℝ
  smooth : ∀ i, ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ) ∞ (weight i)
  support : ∀ i, tsupport (weight i) ⊆ (patch i).chart.source
  compact : ∀ i, HasCompactSupport (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  partition : ∀ x, f x ∈ q.source → ∑ i, weight i x = 1

namespace SubmersionAtlas

variable (P : SubmersionAtlas μ τ ν f q)

def ratio (h : X → ℝ) (i : Fin P.count) (t : B × V) :=
  let x := (P.patch i).chart.symm t
  h x / (P.patch i).jac x

def Smooth (h : X → ℝ) : Prop :=
  ∀ i t, t ∈ (P.patch i).chart.target → ContDiffAt ℝ ∞ (P.ratio h i) t

def localDensity (h : X → ℝ) (i : Fin P.count) (t : B × V) :=
  ChartCutoff.extend (P.patch i).chart (P.weight i) t * P.ratio h i t

def total (h : X → ℝ) (t : B × V) := ∑ i, P.localDensity h i t

def push (h : X → ℝ) (b : B) := ∫ z, P.total h (b,z) ∂ν

variable {P} {h : X → ℝ}

theorem local_support (P : SubmersionAtlas μ τ ν f q) (h : X → ℝ) (i : Fin P.count) :
    HasCompactSupport (P.localDensity h i) ∧ tsupport (P.localDensity h i) ⊆ (P.patch i).chart.target :=
  ⟨(ChartCutoff.compact _ _ (P.compact i) (P.support i)).mul_right,
    tsupport_mul_subset_left.trans (ChartCutoff.inside _ _ (P.compact i) (P.support i))⟩

theorem local_eq (P : SubmersionAtlas μ τ ν f q) (h : X → ℝ) (i : Fin P.count) (x : X)
    (hx : x ∈ (P.patch i).chart.source) :
    P.localDensity h i ((P.patch i).chart x) = P.weight i x * (h x / (P.patch i).jac x) := by
  simp only [localDensity,ChartCutoff.read _ _ hx,ratio,(P.patch i).chart.left_inv hx]

theorem local_smooth (hh : P.Smooth h) (i : Fin P.count) :
    ContDiff ℝ ∞ (P.localDensity h i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t ∈ (P.patch i).chart.target
  · have h' := ChartCutoff.smooth _ _
      (fun y hy => (P.inverse i).contMDiffAt ((P.patch i).chart.open_target.mem_nhds hy))
      (P.compact i) (P.support i) (P.smooth i)
    exact h'.contDiffAt.mul (hh i t ht)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h' => ht ((P.local_support h i).2 h')))

theorem total_smooth (hh : P.Smooth h) : ContDiff ℝ ∞ (P.total h) :=
  ContDiff.sum fun i _ => local_smooth hh i

theorem total_compact (P : SubmersionAtlas μ τ ν f q) (h : X → ℝ) :
    HasCompactSupport (P.total h) := by
  let K := ⋃ i, tsupport (P.localDensity h i)
  have hk : IsCompact K := isCompact_iUnion (fun i => (P.local_support h i).1)
  refine hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk.isClosed)
  intro t ht
  by_contra hn
  exact ht (Finset.sum_eq_zero fun i _ => by
    by_contra h'
    exact hn (mem_iUnion.mpr ⟨i,subset_tsupport _ h'⟩))

theorem slice_compact (P : SubmersionAtlas μ τ ν f q) (h : X → ℝ) (b : B) :
    HasCompactSupport (fun z => P.total h (b,z)) := by
  have hk := (P.total_compact h).image continuous_snd
  exact hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun z hz => ⟨(b,z),subset_tsupport _ hz,rfl⟩) hk.isClosed)

variable [BorelSpace V] [ν.IsAddHaarMeasure]

theorem push_smooth (hh : P.Smooth h) : ContDiff ℝ ∞ (P.push h) := by
  let K := Prod.snd '' tsupport (P.total h)
  have hk : IsCompact K := (P.total_compact h).image continuous_snd
  have he : P.push h = fun b => ∫ z in K, P.total h (b,z) ∂ν := by
    funext b
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      by_contra hn
      exact hz ⟨(b,z),subset_tsupport _ hn,rfl⟩)).symm
  have hr : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (Function.uncurry (fun (b : B) (z : V) => P.total h (b,z))) (univ ×ˢ K) :=
    (total_smooth hh).contDiffOn
  rw [he,← contDiffOn_univ]
  exact hr.parametric_integral (μ := ν) isOpen_univ hk (Set.Subset.refl _) hk.measure_lt_top.ne

theorem push_pos (hh : P.Smooth h) (hs : Function.Surjective f)
    (b : B) (hb : b ∈ q.target) (hp : ∀ x, f x = q.symm b → 0 < h x) :
    0 < P.push h b := by
  have h₀ (i : Fin P.count) (z : V) : 0 ≤ P.localDensity h i (b,z) := by
    by_cases hz : (b,z) ∈ (P.patch i).chart.target
    · let c := (P.patch i).chart
      let x := c.symm (b,z)
      have hx : x ∈ c.source := c.map_target hz
      have he : c x = (b,z) := c.right_inv hz
      have hq : f x ∈ q.source := P.reads i x hx (by rw [show (P.patch i).chart x = _ from he];exact hb)
      have hf : f x = q.symm b := (q.left_inv hq).symm.trans
        (congrArg q.symm ((P.projects i x hx).symm.trans (congrArg Prod.fst he)))
      rw [← he,P.local_eq h i x hx]
      exact mul_nonneg (P.nonneg _ _) (div_pos (hp _ hf) ((P.patch i).positive x hx)).le
    · exact le_of_eq (not_not.mp (fun h' => hz ((P.local_support h i).2 (subset_tsupport _ h')))).symm
  obtain ⟨x,hx⟩ := hs (q.symm b)
  have hp' := P.partition x (hx.symm ▸ q.map_target hb)
  obtain ⟨i,hi⟩ : ∃ i, 0 < P.weight i x := by
    by_contra! hn
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    exact not_le_of_gt zero_lt_one (hp' ▸ hh)
  have hm := P.support i (subset_tsupport _ hi.ne')
  let z := ((P.patch i).chart x).2
  have e : (P.patch i).chart x = (b,z) :=
    Prod.ext ((P.projects i x hm).trans (by rw [hx,q.right_inv hb])) rfl
  have hv : 0 < P.total h (b,z) := by
    apply Finset.sum_pos' (fun a _ => h₀ a z)
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [← e,P.local_eq h i x hm]
    exact mul_pos hi (div_pos (hp x hx) ((P.patch i).positive _ hm))
  have hc : Continuous (fun z => P.total h (b,z)) :=
    (total_smooth hh).continuous.comp (continuous_const.prodMk continuous_id)
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (P.slice_compact h b))
    (fun z => Finset.sum_nonneg fun i _ => h₀ i z) hv.ne'

omit [BorelSpace V] [ν.IsAddHaarMeasure] in
theorem push_congr {k : X → ℝ} (b : B) (hb : b ∈ q.target)
    (e : ∀ x, f x = q.symm b → h x = k x) :
    P.push h b = P.push k b := by
  apply integral_congr_ae
  filter_upwards with z
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let c := (P.patch i).chart
  by_cases hz : (b,z) ∈ c.target
  · let x := c.symm (b,z)
    have hx : x ∈ c.source := c.map_target hz
    have he : c x = (b,z) := c.right_inv hz
    have hq := P.reads i x hx (by rw [show (P.patch i).chart x = _ from he];exact hb)
    have hf : f x = q.symm b := (q.left_inv hq).symm.trans
      (congrArg q.symm ((P.projects i x hx).symm.trans (congrArg Prod.fst he)))
    rw [← he,P.local_eq h i x hx,P.local_eq k i x hx,e x hf]
  · simp [localDensity, ChartCutoff.extend,
      show (b,z) ∉ (P.patch i).chart.target from hz]

omit [BorelSpace V] [ν.IsAddHaarMeasure] in
theorem push_zero (P : SubmersionAtlas μ τ ν f q) (b : B) :
    P.push (fun _ => 0) b = 0 := by simp [push,total,localDensity,ratio]

variable {ι : Type*} [Fintype ι] {g : ι → X → ℝ} (hg : ∀ j, P.Smooth (g j))
include hg

omit [BorelSpace V] [ν.IsAddHaarMeasure] in
theorem smooth_sum (a : ι → ℝ) : P.Smooth (fun x => ∑ j, a j * g j x) := by
  intro i t ht
  have eq : P.ratio (fun x => ∑ j, a j * g j x) i =
      fun v => ∑ j, a j * P.ratio (g j) i v := by
    funext v
    simp only [ratio,Finset.sum_div,mul_div_assoc]
  rw [eq]
  exact ContDiffAt.sum (fun j _ => contDiffAt_const.mul (hg j i t ht))

theorem push_sum (a : ι → ℝ) (b : B) :
    P.push (fun x => ∑ j, a j * g j x) b = ∑ j, a j * P.push (g j) b := by
  have hi (j) : Integrable (fun z => a j * P.total (g j) (b,z)) ν :=
    (((total_smooth (hg j)).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (P.slice_compact (g j) b)).const_mul _
  simp only [push,← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [total,localDensity,ratio,Finset.sum_div,Finset.mul_sum,mul_div_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

omit hg

variable [FiniteDimensional ℝ V] [BorelSpace B] [τ.IsAddHaarMeasure] [FiniteDimensional ℝ B]

/-- The projected density tested against a continuous function is the
original density tested against its pullback. The extra cutoff at the
boundary of the base chart only uses the support of the test. -/
theorem test (hh : P.Smooth h) (ψ : B → ℝ) (hc : Continuous ψ)
    (hs : tsupport ψ ⊆ q.target) :
    Integrable ((f ⁻¹' q.source).indicator (fun x => ψ (q (f x)) * h x)) μ ∧
    (∫ b, ψ b * P.push h b ∂τ) =
      ∫ x, (f ⁻¹' q.source).indicator (fun x => ψ (q (f x)) * h x) x ∂μ := by
  let k (i : Fin P.count) (t : B × V) := ψ t.1 * P.localDensity h i t
  let a (i : Fin P.count) (x : X) := (P.patch i).jac x * k i ((P.patch i).chart x)
  have h₁ (i : Fin P.count) : Continuous (k i) :=
    (hc.comp continuous_fst).mul (local_smooth hh i).continuous
  have h₂ (i : Fin P.count) : HasCompactSupport (k i) := (P.local_support h i).1.mul_left
  have ht (i) : Integrable (a i) μ ∧ (∫ x, a i x ∂μ) = ∫ t, k i t ∂τ.prod ν :=
    (P.patch i).transfer _ (h₁ i) (h₂ i) (tsupport_mul_subset_right.trans (P.local_support h i).2)
  have hin (i : Fin P.count) (x : X) (hx : x ∈ (P.patch i).chart.source) :
      a i x = P.weight i x * (ψ (q (f x)) * h x) := by
    unfold a k
    rw [P.projects i x hx, P.local_eq h i x hx]
    have hn := ((P.patch i).positive x hx).ne'
    field_simp
  have hout (i : Fin P.count) (x : X) (hx : x ∉ (P.patch i).chart.source) :
      a i x = 0 := by simp [a,(P.patch i).outside x hx]
  have eq : (f ⁻¹' q.source).indicator (fun x => ψ (q (f x)) * h x) =
      fun x => ∑ i, a i x := by
    funext x
    by_cases hx : f x ∈ q.source
    · rw [indicator_of_mem (show x ∈ f ⁻¹' q.source from hx)]
      have he (i) : a i x = P.weight i x * (ψ (q (f x)) * h x) := by
        by_cases hy : x ∈ (P.patch i).chart.source
        · exact hin _ _ hy
        have hz : P.weight i x = 0 := by
          by_contra hn
          exact hy (P.support i (subset_tsupport _ hn))
        rw [hout _ _ hy,hz,zero_mul]
      simp only [he,← Finset.sum_mul,P.partition _ hx,one_mul]
    · rw [indicator_of_notMem (show x ∉ f ⁻¹' q.source from hx)]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hy : x ∈ (P.patch i).chart.source
      · have hz : ψ (q (f x)) = 0 := by
          by_contra hn
          exact hx (P.reads i x hy (by rw [P.projects i x hy]; exact hs (subset_tsupport _ hn)))
        rw [hin _ _ hy,hz,zero_mul,mul_zero]
      · exact hout _ _ hy
  rw [eq]
  refine ⟨integrable_finsetSum _ fun i _ => (ht i).1,?_⟩
  have hki (i) : Integrable (k i) (τ.prod ν) := (h₁ i).integrable_of_hasCompactSupport (h₂ i)
  rw [integral_finsetSum _ (fun i _ => (ht i).1)]
  simp_rw [fun i => (ht i).2]
  rw [← integral_finsetSum _ (fun i _ => hki i),
    integral_prod _ (integrable_finsetSum _ fun i _ => hki i)]
  apply integral_congr_ae
  filter_upwards with b
  simp only [push, total,k,← Finset.mul_sum,integral_const_mul]

variable [MeasurableSpace S] [ChartedSpace B S] {σ : Measure S}
    {A : VolumeAtlas σ τ} {i : Fin A.count}
    {R : SubmersionAtlas μ τ ν f (A.patch i).chart}

theorem base_test (hh : R.Smooth h) (ψ : S → ℝ) (hc : Continuous ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (A.patch i).chart.source) :
    Integrable (fun x => ψ (f x) * h x) μ ∧
    Integrable (fun s => ψ s * ((A.patch i).jac s * R.push h ((A.patch i).chart s))) σ ∧
    (∫ s, ψ s * ((A.patch i).jac s * R.push h ((A.patch i).chart s)) ∂σ) =
      ∫ x, ψ (f x) * h x ∂μ := by
  let q := (A.patch i).chart
  let t := ChartCutoff.extend q ψ
  have ht : tsupport t ⊆ q.target := ChartCutoff.inside _ _ hk hs
  have htc : Continuous t := by
    apply continuous_of_tsupport
    intro z hz
    apply (hc.continuousAt.comp (q.continuousAt_symm (ht hz))).congr_of_eventuallyEq
    filter_upwards [q.open_target.eventually_mem (ht hz)] with y hy
    exact indicator_of_mem hy _
  have hts := test hh t htc ht
  have eq₁ : (f ⁻¹' q.source).indicator (fun x => t (q (f x)) * h x) =
      fun x => ψ (f x) * h x := by
    funext x
    by_cases hx : f x ∈ q.source
    · rw [indicator_of_mem (show x ∈ f ⁻¹' q.source from hx), show t (q (f x)) = _ from
        ChartCutoff.read q ψ hx]
    · have hz : ψ (f x) = 0 := by by_contra hn; exact hx (hs (subset_tsupport _ hn))
      rw [indicator_of_notMem (show x ∉ f ⁻¹' q.source from hx), hz,zero_mul]
  rw [eq₁] at hts
  have hσ := (A.patch i).transfer (fun b => t b * R.push h b)
    (htc.mul (push_smooth hh).continuous) (ChartCutoff.compact q ψ hk hs).mul_right
    (tsupport_mul_subset_left.trans ht)
  have eq₂ : (fun s => (A.patch i).jac s * (t (q s) * R.push h (q s))) =
      fun s => ψ s * ((A.patch i).jac s * R.push h (q s)) := by
    funext s
    by_cases hs' : s ∈ q.source
    · rw [show t (q s) = _ from ChartCutoff.read q ψ hs',mul_left_comm]
    · simp [(A.patch i).outside s hs']
  rw [eq₂] at hσ
  exact ⟨hts.1,hσ.1,hσ.2.trans hts.2⟩

end SubmersionAtlas
end NonlinearBKNMorphism.Bochner
