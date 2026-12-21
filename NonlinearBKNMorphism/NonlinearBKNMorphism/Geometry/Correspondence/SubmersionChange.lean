import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionIntegral
import Mathlib.Topology.UrysohnsLemma

/-!
# Change of base chart for submersion integrals

The two finite families of source charts can be unrelated. Their
integrals are compared by testing against compactly supported
functions on the overlap of the base charts. The inverse density
of the reference measure on the base converts both local expressions
to functions on that overlap.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set
open scoped Topology

section Tests

variable {S : Type*} [TopologicalSpace S] {U : Set S}

private theorem test_mul {ψ d : S → ℝ} (ho : IsOpen U)
    (hc : Continuous ψ) (ht : tsupport ψ ⊆ U) (hd : ContinuousOn d U) :
    Continuous (fun t => ψ t * d t) := by
  apply continuous_of_tsupport
  intro t h
  exact hc.continuousAt.mul (hd.continuousAt (ho.mem_nhds (ht (tsupport_mul_subset_left h))))

private theorem test_zero [T2Space S] [CompactSpace S] [MeasurableSpace S]
    {σ : Measure S} [σ.IsOpenPosMeasure] {d : S → ℝ}
    (ho : IsOpen U) (hd : ContinuousOn d U)
    (h : ∀ ψ : S → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun t => ψ t * d t) σ ∧ (∫ t, ψ t * d t ∂σ) = 0)
    (s : S) (hs : s ∈ U) : d s = 0 := by
  obtain ⟨V,hv,hsv,hvu,_⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton ho (singleton_subset_iff.mpr hs)
  obtain ⟨η,h₁,h₀,hη,hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := s)) hv.isClosed_compl
    (disjoint_compl_right.mono_left hsv)
  have hi : tsupport η ⊆ U := by
    refine (closure_mono ?_).trans hvu
    intro t ht
    by_contra ht'
    exact ht (h₀ (show t ∈ Vᶜ from ht'))
  let ψ := fun t => η t * d t
  have hc : Continuous ψ := test_mul ho η.continuous hi hd
  have ht : tsupport ψ ⊆ U := tsupport_mul_subset_left.trans hi
  obtain ⟨hint,he⟩ := h ψ hc hη.mul_right ht
  by_contra hne
  have hp : 0 ≤ fun t => ψ t * d t := by
    intro t
    change 0 ≤ η t * d t * d t
    rw [mul_assoc]
    exact mul_nonneg (hn t).1 (mul_self_nonneg _)
  have hs' : ψ s * d s ≠ 0 := by
    have hη' : η s = 1 := h₁ (mem_singleton s)
    simp [ψ,hη',hne]
  exact (integral_pos_of_integrable_nonneg_ne_zero
    (test_mul ho hc ht hd) hint hp hs').ne' he

end Tests

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    [FiniteDimensional ℝ V] [BorelSpace V] [ν.IsAddHaarMeasure]
    [FiniteDimensional ℝ B] [BorelSpace B] [τ.IsAddHaarMeasure]
    [T2Space S] [CompactSpace S] {σ : Measure S} [σ.IsOpenPosMeasure]
    (A : VolumeAtlas σ τ) (hA : A.Regular)
    {i j : Fin A.count}
    {P : SubmersionAtlas μ τ ν f (A.patch i).chart}
    {Q : SubmersionAtlas μ τ ν f (A.patch j).chart}
    {ι : Type*} [Fintype ι] {h : ι → X → ℝ} {g : X → ℝ}

include hA in
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] [BorelSpace B]
    [τ.IsAddHaarMeasure] [T2Space S] [CompactSpace S] [σ.IsOpenPosMeasure] in
private theorem continuous_push (hg : Q.Smooth g) :
    ContinuousOn (fun t => (A.patch j).jac t * Q.push g ((A.patch j).chart t))
      (A.patch j).chart.source :=
  (hA.jac j).mul ((push_smooth hg).continuous.comp_continuousOn
    (A.patch j).chart.continuousOn)

include hA in
/-- A linear relation between source functions with continuous
coefficients pulled back from the base also holds for the pushed
densities, expressed against the common measure on the base. -/
theorem push_change (hh : ∀ k, P.Smooth (h k)) (hg : Q.Smooth g)
    (a : ι → S → ℝ)
    (ha : ∀ k, ContinuousOn (a k) ((A.patch i).chart.source ∩ (A.patch j).chart.source))
    (he : ∀ x, f x ∈ (A.patch i).chart.source ∩ (A.patch j).chart.source →
      g x = ∑ k, a k (f x) * h k x)
    (s : S) (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    (A.patch j).jac s * Q.push g ((A.patch j).chart s) =
      ∑ k, a k s * ((A.patch i).jac s * P.push (h k) ((A.patch i).chart s)) := by
  let U := (A.patch i).chart.source ∩ (A.patch j).chart.source
  have ho : IsOpen U := (A.patch i).chart.open_source.inter (A.patch j).chart.open_source
  let r (k : ι) (t : S) := (A.patch i).jac t * P.push (h k) ((A.patch i).chart t)
  let u (t : S) := (A.patch j).jac t * Q.push g ((A.patch j).chart t)
  let d (t : S) := u t - ∑ k, a k t * r k t
  have hc : ContinuousOn d U := by
    intro t ht
    exact ((continuous_push A hA hg).mono (show U ⊆ (A.patch j).chart.source from
      inter_subset_right) t ht).sub (tendsto_finsetSum _ (fun k _ =>
        (ha k t ht).mul ((continuous_push A hA (hh k)).mono inter_subset_left t ht)))
  apply sub_eq_zero.mp
  refine test_zero (σ := σ) (d := d) ho hc ?_ s ⟨hi,hj⟩
  intro ψ hψ hk ht
  let φ (k : ι) (t : S) := ψ t * a k t
  have hq := base_test hg ψ hψ hk (ht.trans inter_subset_right)
  have hp (k : ι) := base_test (hh k) (φ k) (test_mul ho hψ ht (ha k)) hk.mul_right
    (tsupport_mul_subset_left.trans (ht.trans inter_subset_left))
  have eq : (fun t => ψ t * d t) = fun t => ψ t * u t - ∑ k, φ k t * r k t := by
    funext t
    simp only [d,φ,mul_sub,Finset.mul_sum,mul_assoc]
  have e : (fun x => ψ (f x) * g x) = fun x => ∑ k, φ k (f x) * h k x := by
    funext x
    by_cases hx : f x ∈ U
    · simp only [φ,he x hx,Finset.mul_sum,mul_assoc]
    · have hn : ψ (f x) = 0 := by
        by_contra hne
        exact hx (ht (subset_tsupport _ hne))
      simp [φ,hn]
  have hr (k : ι) : Integrable (fun t => φ k t * r k t) σ := (hp k).2.1
  have hu : Integrable (fun t => ψ t * u t) σ := hq.2.1
  rw [eq]
  refine ⟨hu.sub (integrable_finsetSum _ (fun k _ => hr k)),?_⟩
  rw [integral_sub hu (integrable_finsetSum _ (fun k _ => hr k)),
    integral_finsetSum _ (fun k _ => hr k),sub_eq_zero]
  refine hq.2.2.trans ?_
  rw [e,integral_finsetSum _ (fun k _ => (hp k).1)]
  exact Finset.sum_congr rfl (fun k _ => (hp k).2.2.symm)

end NonlinearBKNMorphism.Bochner.SubmersionAtlas
