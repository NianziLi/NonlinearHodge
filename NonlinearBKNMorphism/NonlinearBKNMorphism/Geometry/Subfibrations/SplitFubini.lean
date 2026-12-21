import NonlinearBKNMorphism.Analysis.Integration.CoordinateVolume
import NonlinearBKNMorphism.Analysis.Integration.Partition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fiber integration from the Jacobians of projecting charts

Use one chart on the total space, its restriction to the compact fiber,
and a chart on the base. The density identity in those coordinates
implies the integral identity for a test supported in the chart. A
partition of unity removes the support condition.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SplitFubini

open MeasureTheory Set Filter DensityChart
open scoped Topology Manifold ContDiff

section Product

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
    [BorelSpace B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] (ν : Measure V) [ν.IsAddHaarMeasure]
    {g : B × V → ℝ}

omit [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [NormedSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] [ν.IsAddHaarMeasure] in
private theorem support_first (hk : HasCompactSupport g) :
    tsupport (fun b => ∫ z, g (b,z) ∂ν) ⊆ Prod.fst '' tsupport g := by
  apply closure_minimal _ (IsCompact.image hk continuous_fst).isClosed
  intro b hb
  by_contra h
  have h₀ (z : V) : g (b,z) = 0 := by
    by_contra hn
    exact h ⟨(b,z),subset_tsupport g hn,rfl⟩
  exact hb (by simp [h₀])

omit [MeasurableSpace B] [BorelSpace B] in
private theorem continuous_first (hc : Continuous g) (hk : HasCompactSupport g) :
    Continuous (fun b => ∫ z, g (b,z) ∂ν) := by
  let K : Set V := Prod.snd '' tsupport g
  have hK : IsCompact K := IsCompact.image hk continuous_snd
  have h := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun b z => g (b,z)) hc hK
  apply h.congr
  intro b
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  by_contra hn
  exact hz ⟨(b,z),subset_tsupport g hn,rfl⟩

omit [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem support_slice (hk : HasCompactSupport g) (b : B) :
    HasCompactSupport (fun z => g (b,z)) ∧
    tsupport (fun z => g (b,z)) ⊆ {z | (b,z) ∈ tsupport g} := by
  have hs : tsupport (fun z => g (b,z)) ⊆ {z | (b,z) ∈ tsupport g} := by
    apply closure_minimal _ ((isClosed_tsupport g).preimage
      (continuous_const.prodMk continuous_id))
    exact fun _ hz => subset_tsupport g hz
  refine ⟨?_,hs⟩
  exact (IsCompact.image hk continuous_snd).of_isClosed_subset
    (isClosed_tsupport _) (fun z hz => ⟨(b,z), hs hz, rfl⟩)

end Product

variable {B V X S : Type*} {Y : S → Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [TopologicalSpace S] [∀ s, TopologicalSpace (Y s)]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace B] [BorelSpace V]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace S] [BorelSpace S]
    [∀ s, MeasurableSpace (Y s)] [∀ s, BorelSpace (Y s)]
    {τ : Measure B} {ν : Measure V} [τ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {μ : Measure X} {σ : Measure S} {δ : (s : S) → Measure (Y s)}
    {incl : (s : S) → Y s → X} {K : ℝ}
    {c : OpenPartialHomeomorph X (B × V)} {q : OpenPartialHomeomorph S B}

/-- The three coordinate Jacobians and their compatibility in a product chart. -/
structure Patch (μ : Measure X) (σ : Measure S) (δ : (s : S) → Measure (Y s))
    (τ : Measure B) (ν : Measure V) (incl : (s : S) → Y s → X) (K : ℝ)
    (c : OpenPartialHomeomorph X (B × V)) (q : OpenPartialHomeomorph S B) where
  total : InverseDensity μ (τ.prod ν) c
  base : InverseDensity σ τ q
  maps : ∀ x ∈ c.source, (c x).1 ∈ q.target
  outside : ∀ s, s ∉ q.source → ∀ y, incl s y ∉ c.source
  slice : ∀ s ∈ q.source, ∃ (r : OpenPartialHomeomorph (Y s) V)
    (j : InverseDensity (δ s) ν r), r.source = incl s ⁻¹' c.source ∧
    r.target = {z | (q s,z) ∈ c.target} ∧ ∀ y ∈ r.source,
      c (incl s y) = (q s,r y) ∧ K * total.J (incl s y) = base.J s * j.J y

variable (A : Patch μ σ δ τ ν incl K c q)
    {h : X → ℝ} (hc : Continuous h) (hk : HasCompactSupport h) (hs : tsupport h ⊆ c.source)

namespace Patch

include hc hk hs

omit [BorelSpace S] [∀ s, BorelSpace (Y s)] in
theorem transfer :
    ∃ g : B × V → ℝ, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ c.target ∧
      (∀ x, h x = c.source.indicator A.total.J x * g (c x)) ∧
      Integrable h μ ∧ (∫ x, h x ∂μ) = ∫ t, g t ∂τ.prod ν := by
  let w := fun x => h x * (A.total.J x)⁻¹
  let g := ChartCutoff.extend c w
  have hw : tsupport w ⊆ tsupport h := tsupport_mul_subset_left
  have hg := ChartCutoff.inside c w hk.mul_right (hw.trans hs)
  have hgk := ChartCutoff.compact c w hk.mul_right (hw.trans hs)
  have hgc : Continuous g := by
    apply continuous_of_tsupport
    intro z hz
    have ht := hg hz
    have h₀ := c.continuousAt_symm ht
    have h₁ := A.total.regular.continuousAt (c.open_source.mem_nhds (c.map_target ht))
    apply ((hc.continuousAt.mul (h₁.inv₀ (A.total.positive _ (c.map_target ht)).ne')).comp
      h₀).congr_of_eventuallyEq
    filter_upwards [c.open_target.eventually_mem ht] with y hy
    exact indicator_of_mem hy _
  have he (x : X) : h x = c.source.indicator A.total.J x * g (c x) := by
    by_cases hx : x ∈ c.source
    · rw [indicator_of_mem hx,show g (c x) = w x from ChartCutoff.read _ _ hx]
      have h₀ := (A.total.positive _ hx).ne'
      unfold w
      field_simp
    rw [indicator_of_notMem hx,zero_mul]
    exact not_ne_iff.mp fun hn => hx (hs (subset_tsupport _ hn))
  refine ⟨g,hgc,hgk,hg,he,?_⟩
  rw [funext he]
  exact A.total.changeOfVariables g hgc hgk hg

include A in
theorem integral :
    Integrable h μ ∧ (∀ s, Integrable (fun y => K * h (incl s y)) (δ s)) ∧
    Integrable (fun s => ∫ y, K * h (incl s y) ∂δ s) σ ∧
    (∫ x, h x ∂μ) = ∫ s, ∫ y, K * h (incl s y) ∂δ s ∂σ := by
  obtain ⟨g,hg,hgc,hgs,he,hi,hμ⟩ := A.transfer hc hk hs
  let m := fun b => ∫ z, g (b,z) ∂ν
  have hm : HasCompactSupport m :=
    (IsCompact.image hgc continuous_fst).of_isClosed_subset (isClosed_tsupport _)
      (support_first ν hgc)
  have ht : tsupport m ⊆ q.target := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := support_first ν hgc hb
    have h₀ := A.maps _ (c.map_target (hgs ht))
    rwa [c.right_inv (hgs ht)] at h₀
  have heq (s : S) : Integrable (fun y => K * h (incl s y)) (δ s) ∧
      (∫ y, K * h (incl s y) ∂δ s) = q.source.indicator A.base.J s * m (q s) := by
    by_cases hq : s ∈ q.source
    · obtain ⟨r,j,hr,hr',hr₀⟩ := A.slice s hq
      have hsub : tsupport (fun z => g (q s,z)) ⊆ r.target := by
        rw [hr']
        exact fun z hz => hgs ((support_slice hgc (q s)).2 hz)
      have hxx := j.changeOfVariables _ (hg.comp (continuous_const.prodMk continuous_id))
        (support_slice hgc (q s)).1 hsub
      have hlocal : (fun y => K * h (incl s y)) = (fun y =>
          A.base.J s * (r.source.indicator j.J y * g (q s,r y))) := by
        funext y
        rw [he]
        by_cases hy : y ∈ r.source
        · have hx : incl s y ∈ c.source := by rwa [hr] at hy
          rw [indicator_of_mem hx,indicator_of_mem hy,(hr₀ y hy).1,← mul_assoc,(hr₀ y hy).2,
            mul_assoc]
        have hx : incl s y ∉ c.source := by rwa [hr] at hy
        rw [indicator_of_notMem hx,indicator_of_notMem hy,zero_mul,zero_mul,mul_zero,mul_zero]
      rw [hlocal,indicator_of_mem hq,integral_const_mul]
      exact ⟨hxx.1.const_mul _,congrArg (A.base.J s * ·) hxx.2⟩
    have hzero (y) : h (incl s y) = 0 :=
      not_ne_iff.mp fun hn => A.outside s hq y (hs (subset_tsupport _ hn))
    simp only [hzero,mul_zero,indicator_of_notMem hq,zero_mul]
    exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  have hx := A.base.changeOfVariables m (continuous_first ν hg hgc) hm ht
  refine ⟨hi,fun s => (heq s).1,?_,?_⟩
  · simp_rw [fun s => (heq s).2]
    exact hx.1
  · simp_rw [fun s => (heq s).2]
    rw [hμ,hx.2,integral_prod _ (hg.integrable_of_hasCompactSupport hgc)]

end Patch

variable [T2Space X] [CompactSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]

/-- The formula for continuous functions on a compact total space.
The fiber manifolds may vary with the base point. -/
theorem disintegration
    (cover : ∀ x : X, ∃ (c : OpenPartialHomeomorph X (B × V))
      (q : OpenPartialHomeomorph S B), x ∈ c.source ∧ Nonempty (Patch μ σ δ τ ν incl K c q))
    (h : X → ℝ) (hc : Continuous h) :
    Integrable h μ ∧ Integrable (fun s => ∫ y, K * h (incl s y) ∂δ s) σ ∧
    (∫ x, h x ∂μ) = K * ∫ s, ∫ y, h (incl s y) ∂δ s ∂σ := by
  classical
  choose c q mem hq using cover
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (c x).source) (fun x => (c x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  have hU : univ ⊆ ⋃ i : t, (c i).source := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B × V) isClosed_univ
    (fun i : t => (c i).source) (fun i => (c i).open_source) hU
  let w (i : t) (x : X) := ρ i x * h x
  have hp (i : t) := (Classical.choice (hq i)).integral (h := w i)
    ((ρ i).contMDiff.continuous.mul hc) (HasCompactSupport.of_compactSpace _)
    (tsupport_mul_subset_left.trans (hρ i))
  have hw (x : X) : ∑ i, w i x = h x := by
    unfold w
    rw [← Finset.sum_mul,ρ.sum_finsupport' x (mem_univ _) (Finset.subset_univ _),one_mul]
  have hj (s : S) : (∫ y, K * h (incl s y) ∂δ s) =
      ∑ i, ∫ y, K * w i (incl s y) ∂δ s := by
    rw [← integral_finsetSum _ fun i _ => (hp i).2.1 s]
    simp_rw [← Finset.mul_sum,hw]
  have hf : (fun x => ∑ i, w i x) = h := funext hw
  refine ⟨hf ▸ integrable_finsetSum _ (fun i _ => (hp i).1),?_,?_⟩
  · simp_rw [hj]
    exact integrable_finsetSum _ fun i _ => (hp i).2.2.1
  · have e : (∫ x, h x ∂μ) = ∫ s, ∫ y, K * h (incl s y) ∂δ s ∂σ := by
      simp_rw [hj]
      rw [← hf,integral_finsetSum _ (fun i _ => (hp i).1),
        integral_finsetSum _ (fun i _ => (hp i).2.2.1)]
      exact Finset.sum_congr rfl fun i _ => (hp i).2.2.2
    simpa only [integral_const_mul] using e

end NonlinearBKNMorphism.Bochner.SplitFubini

