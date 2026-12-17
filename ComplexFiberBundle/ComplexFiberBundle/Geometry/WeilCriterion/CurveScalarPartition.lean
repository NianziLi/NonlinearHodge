import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveFrames
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.ShrinkingLemma

/-! Finite smooth partitions and buffered cutoffs for the actual Weil chart
system. The functions use no global choice of a compatible manifold atlas. -/
noncomputable section
open TopologicalSpace Filter Set
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry.Weil.Remak
namespace ComplexFiberBundle.Cohomology.SerreDuality
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

theorem planar_cutoff {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ L : Set ℂ, ∃ f : ℂ → ℝ, IsCompact L ∧ L ⊆ U ∧ ContDiff ℝ ∞ f ∧
    (∀ z, 0 ≤ f z) ∧ (∀ z ∉ L, f z = 0) ∧ ∀ z ∈ K, ∀ᶠ w in 𝓝 z, f w = 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f,hf,h0,hb⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,ℂ) hK.isClosed hKL (n:=⊤)
  refine ⟨L,f,hL,hLU,contMDiff_iff_contDiff.mp f.contMDiff,fun z => (hb z).1,h0,?_⟩
  intro z hz
  exact hf.filter_mono (nhds_le_nhdsSet hz)

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ} (e : CurveFrames O J)

private lemma chart_cutoff (i : ι) {K : Set S} (hK : IsCompact K) (hKU : K ⊆ O i) :
    ∃ L : Set ℂ, ∃ f : ℂ → ℝ, IsCompact L ∧ L ⊆ (e.chart i).target ∧ ContDiff ℝ ∞ f ∧
    (∀ z, 0 ≤ f z) ∧ (∀ z ∉ L, f z = 0) ∧ ∀ z ∈ (e.chart i) '' K, ∀ᶠ w in 𝓝 z, f w = 1 := by
  have hi : K ⊆ (e.chart i).source := fun _ h => e.mem (hKU h)
  refine planar_cutoff (hK.image_of_continuousOn ((e.chart i).continuousOn.mono hi))
    (e.chart i).open_target ?_
  rintro _ ⟨s,h,rfl⟩
  exact (e.chart i).map_source (hi h)

/-- A second family of cutoffs, equal to one on a neighborhood of each
closed chart support and supported compactly inside the planar target. -/
theorem curveScalarCutoff [CompactSpace S] (ρ : ι → S → ℂ) (hs : ∀ i, tsupport (ρ i) ⊆ O i) :
    ∃ χ : ι → ℂ → ℂ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ (e.chart i).target) ∧
      ∀ i, ∀ z ∈ (e.chart i) '' tsupport (ρ i), ∀ᶠ w in 𝓝 z, χ i w = 1 := by
  choose L f hL hi hd _hn h0 h1 using
    fun i => chart_cutoff e i (isClosed_tsupport _).isCompact (hs i)
  let χ (i : ι) (z : ℂ) : ℂ := f i z
  have ht (i : ι) : tsupport (χ i) ⊆ L i := by
    apply closure_minimal _ (hL i).isClosed
    intro z hz
    by_contra ho
    exact hz (by simp [χ,h0 i z ho])
  refine ⟨χ,fun i => Complex.ofRealCLM.contDiff.comp (hd i),
    fun i => (hL i).of_isClosed_subset (isClosed_tsupport _) (ht i),fun i => (ht i).trans (hi i),?_⟩
  intro i z hz
  filter_upwards [h1 i z hz] with w hw
  simp [χ,hw]

private lemma change_smooth (i j : ι) {z : ℂ} (hz : z ∈ (e.chart i).target)
    (hj : (e.chart i).symm z ∈ (e.chart j).source) :
    ContDiffAt ℝ ∞ (e.chart j ∘ (e.chart i).symm) z := by
  let g := (e.chart i).symm.trans (e.chart j)
  have hd : DifferentiableOn ℂ g g.source := by
    intro w hw
    let x := (e.chart i).symm w
    have h₁ : x ∈ O i := by
      change x ∈ (O i : Set S)
      rw [← e.source]
      exact (e.chart i).map_target hw.1
    have h₂ : x ∈ O j := by
      change x ∈ (O j : Set S)
      rw [← e.source]
      exact hw.2
    have h := e.in_chart h₁ ((e.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds h₂))
    rw [(e.chart i).right_inv hw.1] at h
    exact h.differentiableWithinAt
  have h : ContDiffAt ℂ ∞ g z := (hd.analyticOnNhd g.open_source z ⟨hz,hj⟩).contDiffAt
  exact h.restrict_scalars ℝ

private lemma localized [T2Space S] (k : ι) {K : Set S} (hK : IsCompact K)
    (hKU : K ⊆ O k) : ∃ b : S → ℝ,
    (∀ i, ∀ z ∈ (e.chart i).target, ContDiffAt ℝ ∞ (b ∘ (e.chart i).symm) z) ∧
    tsupport b ⊆ O k ∧ (∀ s, 0 ≤ b s) ∧ (∀ s ∈ K, b s = 1) := by
  classical
  obtain ⟨L,f,hL,hU,hd,hn,h0,h1⟩ := chart_cutoff e k hK hKU
  let c := e.chart k
  let F := c.symm '' L
  have hc : IsCompact F := hL.image_of_continuousOn (c.symm.continuousOn.mono hU)
  have hf : F ⊆ c.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_target (hU hz)
  let b : S → ℝ := fun s => if s ∈ c.source then f (c s) else 0
  have hoff (s : S) (hs : s ∉ F) : b s = 0 := by
    by_cases h : s ∈ c.source
    · have h' : c s ∉ L := fun hm => hs ⟨_,hm,c.left_inv h⟩
      simp [b,h,h0 _ h']
    · simp [b,h]
  refine ⟨b,?_,?_,?_,?_⟩
  · intro i z hz
    by_cases h : (e.chart i).symm z ∈ c.source
    · have hm := change_smooth e i k hz h
      apply (hd.contDiffAt.comp z hm).congr_of_eventuallyEq
      have hx := ((e.chart i).continuousAt_symm hz).preimage_mem_nhds
        (c.open_source.mem_nhds h)
      filter_upwards [hx] with w hw
      exact ite_eq_left (show (e.chart i).symm w ∈ c.source from hw)
    · have hm : (e.chart i).symm z ∈ Fᶜ := fun h' => h (hf h')
      have hx := ((e.chart i).continuousAt_symm hz).preimage_mem_nhds
        (hc.isClosed.isOpen_compl.mem_nhds hm)
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hx] with w hw
      exact hoff _ hw
  · have hts : tsupport b ⊆ F := by
      apply closure_minimal _ hc.isClosed
      intro s hs
      by_contra h
      exact hs (hoff s h)
    rw [← e.source]
    exact hts.trans hf
  · intro s
    dsimp [b]
    split
    · exact hn _
    · exact le_rfl
  · intro s hs
    have h : c s ∈ (e.chart k) '' K := ⟨s,hs,rfl⟩
    have hh : s ∈ c.source := e.mem (hKU hs)
    rw [show b s = f (c s) from ite_eq_left hh]
    exact (h1 _ h).self_of_nhds

/-- A smooth finite partition indexed by the given curve frames.
Each weight is obtained by normalizing a nonnegative real cutoff. -/
theorem curveScalarPartition [CompactSpace S] [T2Space S] [Fintype ι]
    (hcov : ∀ s, ∃ i, s ∈ O i) :
    ∃ ρ : ι → S → ℂ,
      (∀ i k, ContDiffOn ℝ ∞ (ρ k ∘ (e.chart i).symm) (e.chart i).target) ∧
      (∀ i, tsupport (ρ i) ⊆ (O i : Set S)) ∧ ∀ s, ∑ i, ρ i s = 1 := by
  have hu : univ ⊆ ⋃ i, (O i : Set S) := fun s _ => mem_iUnion.mpr (hcov s)
  obtain ⟨K,hcov',_,hsub,hK⟩ := exists_subset_iUnion_compact_subset_t2space isCompact_univ
    (fun i => (O i).isOpen) (fun _ _ => Set.toFinite _) hu
  choose b hb hb' hn h1 using fun i => localized e i (hK i) (hsub i)
  let m (s : S) := ∑ i, b i s
  have hp (s : S) : 0 < m s := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov' (mem_univ s))
    have hh : 0 < b i s := by rw [h1 i s hi]; exact zero_lt_one
    exact hh.trans_le (Finset.single_le_sum (f:=fun i => b i s) (fun j _ => hn j s)
      (Finset.mem_univ _))
  let ρ (k : ι) (s : S) : ℂ := ↑(b k s / m s)
  refine ⟨ρ,?_,?_,?_⟩
  · intro i k z hz
    have hm : ContDiffAt ℝ ∞ (m ∘ (e.chart i).symm) z :=
      ContDiffAt.sum (s:=Finset.univ) (f:=fun j => b j ∘ (e.chart i).symm) (fun j _ => hb j i z hz)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hb k i z hz).div hm (hp _).ne')).contDiffWithinAt
  · intro i
    refine Subset.trans (closure_mono ?_) (hb' i)
    intro s hs
    change b i s ≠ 0
    intro h
    exact hs (by simp [ρ,h])
  · intro s
    simp only [ρ,← Complex.ofReal_sum,← Finset.sum_div]
    change ((m s / m s : ℝ) : ℂ) = 1
    rw [div_self (hp s).ne',Complex.ofReal_one]

end ComplexFiberBundle.Cohomology.SerreDuality
end
