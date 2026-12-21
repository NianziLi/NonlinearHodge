import NonlinearBKNMorphism.Geometry.Energy.SmoothAdjointCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Smooth partitions on the compact curve for descent of marked
principal deformations in the calculation of Li–Sheng near line 2749.
The cutoffs are constructed in the actual holomorphic coordinate atlas. -/

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

theorem smooth_chart_change (j : CurveAtlas X ι) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    ContDiffAt ℝ ∞ (fun w => j.e k ((j.e i).symm w)) (j.e i x) := by
  let S := (j.e i).target ∩ ((j.e i).symm ⁻¹' (j.e k).source)
  let f := fun w => j.e k ((j.e i).symm w)
  have hs : S ∈ 𝓝 (j.e i x) := near_coords j i x hi ((j.e k).open_source.mem_nhds hk)
  have hd : DifferentiableOn ℂ f S := by
    intro z hz
    have h := j.compatible i k ((j.e i).symm z) ((j.e i).map_target hz.1) hz.2
    rw [(j.e i).right_inv hz.1] at h
    exact h.differentiableWithinAt
  have ha : AnalyticAt ℂ f (j.e i x) := hd.analyticAt hs
  have hc : ContDiffAt ℂ ∞ f (j.e i x) := ha.contDiffAt
  exact hc.restrict_scalars ℝ

structure CurveCut (j : CurveAtlas X ι) (x : X) (U : Set X) where
  f : X → ℝ
  core : ∀ᶠ y in 𝓝 x, f y = 1
  small : ∀ y, y ∉ U → ∀ᶠ t in 𝓝 y, f t = 0
  smooth : ∀ y i, y ∈ (j.e i).source →
    ContDiffAt ℝ ∞ (fun w => f ((j.e i).symm w)) (j.e i y)

theorem cut_exists [T2Space X] (j : CurveAtlas X ι) (x : X) (U : Set X)
    (hU : U ∈ 𝓝 x) : Nonempty (CurveCut j x U) := by
  obtain ⟨i, hi⟩ := j.cover x
  let e := j.e i
  let z := e x
  have hs : e.target ∩ (e.symm ⁻¹' U) ∈ 𝓝 z := near_coords j i x hi hU
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let K := e.symm '' Metric.closedBall z r
  have hc : ContinuousOn e.symm (Metric.closedBall z r) :=
    e.symm.continuousOn.mono (fun _ h => (hsub h).1)
  have hK : IsClosed K := ((isCompact_closedBall z r).image_of_continuousOn hc).isClosed
  have kU : K ⊆ U := by
    rintro y ⟨w, hw, rfl⟩
    exact (hsub hw).2
  let f : X → ℝ := fun y => if y ∈ e.source then b (e y) else 0
  have out (y : X) (hy : y ∉ K) : f y = 0 := by
    by_cases he : y ∈ e.source
    · have hl : r ≤ dist (e y) z := by
        apply le_of_not_gt
        intro h
        exact hy ⟨e y, Metric.mem_closedBall.mpr h.le, e.left_inv he⟩
      dsimp only [f]
      rw [if_pos he]
      exact b.zero_of_le_dist hl
    · simp only [f, if_neg he]
  have nearOut (y : X) (hy : y ∉ K) : ∀ᶠ t in 𝓝 y, f t = 0 := by
    have h : ∀ᶠ t in 𝓝 y, t ∉ K := hK.isOpen_compl.mem_nhds hy
    exact h.mono (fun t ht => out t ht)
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · have h₁ : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hi
    have h₂ : ∀ᶠ y in 𝓝 x, e y ∈ Metric.closedBall z b.rIn :=
      (e.continuousAt hi).tendsto.eventually (Metric.closedBall_mem_nhds z b.rIn_pos)
    refine (h₁.and h₂).mono ?_
    intro y hy
    dsimp only [f]
    rw [if_pos hy.1]
    exact b.one_of_mem_closedBall hy.2
  · intro y hy
    exact nearOut y (fun h => hy (kU h))
  · intro y k hk
    by_cases hy : y ∈ K
    · have he : y ∈ e.source := by
        obtain ⟨w, hw, ew⟩ := hy
        rw [← ew]
        exact e.map_target (hsub hw).1
      have hb : ContDiff ℝ ∞ (fun v => b v) := b.contDiff
      have h : ContDiffAt ℝ ∞ (fun w => b (e ((j.e k).symm w))) (j.e k y) :=
        hb.contDiffAt.comp _ (smooth_chart_change j k i y hk he)
      refine h.congr_of_eventuallyEq ?_
      refine (near_coords j k y hk (e.open_source.mem_nhds he)).mono ?_
      intro w hw
      simp only [f, if_pos hw.2]
    · have h : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) (j.e k y) := contDiffAt_const
      refine h.congr_of_eventuallyEq ?_
      have hn := near_coords j k y hk (U := {t | f t = 0}) (nearOut y hy)
      exact hn.mono (fun _ hw => hw.2)

/-- Finite smooth weights subordinate to a pointed neighborhood cover.
The support condition is expressed by actual vanishing on a neighborhood. -/
structure Weights (j : CurveAtlas X ι) (U : X → Set X) where
  indices : Finset X
  val : X → X → ℂ
  total : ∀ y, ∑ a ∈ indices, val a y = 1
  small : ∀ a y, y ∉ U a → ∀ᶠ t in 𝓝 y, val a t = 0
  smooth : ∀ a y i, y ∈ (j.e i).source →
    ContDiffAt ℝ ∞ (fun w => val a ((j.e i).symm w)) (j.e i y)

theorem weights_exist [T2Space X] [CompactSpace X] (j : CurveAtlas X ι)
    (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) : Nonempty (Weights j U) := by
  let b (x : X) := Classical.choice (cut_exists j x (U x) (hU x))
  let O := fun x => interior {y | (b x).f y = 1}
  have ho : ∀ x, IsOpen (O x) := fun _ => isOpen_interior
  have cover : (univ : Set X) ⊆ ⋃ x, O x := by
    intro y _
    exact mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (b y).core⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O ho cover
  let d := fun y => ∑ a ∈ s, (b a).f y * (b a).f y
  have pos (y : X) : 0 < d y := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨ha', hya⟩ := mem_iUnion.mp ha
    have he : (b a).f y = 1 := interior_subset hya
    refine Finset.sum_pos' (fun k _ => mul_self_nonneg ((b k).f y)) ?_
    refine ⟨a, ha', ?_⟩
    rw [he, one_mul]
    exact zero_lt_one
  let w : X → X → ℂ := fun a y => ((b a).f y * (b a).f y / d y) • (1 : ℂ)
  refine ⟨⟨s, w, ?_, ?_, ?_⟩⟩
  · intro y
    have e : (∑ a ∈ s, (b a).f y * (b a).f y / d y) = 1 := by
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (pos y))
    change (∑ a ∈ s, ((b a).f y * (b a).f y / d y) • (1 : ℂ)) = 1
    rw [← Finset.sum_smul, e, one_smul]
  · intro a y hy
    refine ((b a).small y hy).mono ?_
    intro t ht
    simp only [w, ht, zero_mul, zero_div, zero_smul]
  · intro a y i hi
    have ha := (b a).smooth y i hi
    have hd : ContDiffAt ℝ ∞ (fun z => d ((j.e i).symm z)) (j.e i y) := by
      refine smooth_sum (fun k z => (b k).f ((j.e i).symm z) * (b k).f ((j.e i).symm z))
        (j.e i y) ?_ s
      intro k
      exact ((b k).smooth y i hi).mul ((b k).smooth y i hi)
    have hn : d ((j.e i).symm (j.e i y)) ≠ 0 := by
      rw [(j.e i).left_inv hi]
      exact ne_of_gt (pos y)
    exact ((ha.mul ha).div hd hn).smul contDiffAt_const

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  {C : GroupFrame G L n} {P : Principal C j Y} {U : X → Set X}

def Weights.term (W : Weights j U) (k : X) (a : Table ι L) : Table ι L :=
  fun i z => W.val k ((j.e i).symm z) • a i z

theorem Weights.regular_term (W : Weights j U) (k : X) (a : Table ι L) (x : X)
    (ha : x ∈ U k → FormAt P weightZero a x) : FormAt P weightZero (W.term k a) x := by
  by_cases hx : x ∈ U k
  · constructor
    · intro i hi l
      simp only [Weights.term, map_smul, smul_eq_mul]
      exact (W.smooth k x i hi).mul ((ha hx).smooth i hi l)
    · intro i m hi hm
      have e := (ha hx).glue i m hi hm
      simp only [weightZero, one_smul] at e
      simp only [Weights.term, (j.e i).left_inv hi, (j.e m).left_inv hm,
        weightZero, one_smul, e, map_smul]
  · apply (FormAt.zero P weightZero x).congr
    intro i hi
    have hn := near_coords j i x hi (U := {y | W.val k y = 0}) (W.small k x hx)
    refine hn.mono ?_
    intro z hz
    have he : W.val k ((j.e i).symm z) = 0 := hz.2
    simp only [Weights.term, he, zero_smul, Pi.zero_apply]

end ComplexFiberBundle.Geometry.Energy.HiggsJets

end
