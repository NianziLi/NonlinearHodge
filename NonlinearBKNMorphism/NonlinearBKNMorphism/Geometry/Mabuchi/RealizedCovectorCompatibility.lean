import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveAtlasApproximation

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/-- The inverse change of parameters maps the exceptional set on the
overlap to a null set. There is no measurability condition on the predicate. -/
theorem ae_changeParam [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (c d : Patch n Y)
    {P : Coord n → Prop} (hP : ∀ᵐ z ∂chartLebesgue n, z ∈ d.dom → P z) :
    ∀ᵐ x ∂chartLebesgue n, x ∈ c.dom → c.param x ∈ chartSet d →
      P (changeParam c d x) := by
  let B := {z | z ∈ d.dom ∧ d.param z ∈ chartSet c ∧ ¬ P z}
  have hB : chartLebesgue n B = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hP)
    exact fun z hz h => hz.2.2 (h hz.1)
  have hd : DifferentiableOn ℝ (changeParam d c) B := fun z hz =>
    ((transition_data d c hz.1 hz.2.1).2.1.restrictScalars ℝ).differentiableWithinAt
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (chartLebesgue n) hd hB
  apply ae_iff.mpr
  refine measure_mono_null ?_ hi
  intro x hx
  change ¬ (x ∈ c.dom → c.param x ∈ chartSet d → P (changeParam c d x)) at hx
  push Not at hx
  obtain ⟨hx,hy,hbad⟩ := hx
  have he : d.param (changeParam c d x) = c.param x := (readSpec d hy).2.1
  refine ⟨changeParam c d x,⟨(readSpec d hy).1,?_,hbad⟩,?_⟩
  · rw [he]
    exact ⟨x,hx,rfl⟩
  · change reader c (d.param (changeParam c d x)) = x
    rw [he]
    exact (Classical.choose_spec (patchInverse c)).1 x hx

variable {A : Forms n Y} {W : ℕ → poissonFields n Y} {β : OneForm n Y}

/-- Passing from compact-set convergence to a common full-measure
set for all directions in the entire chart. -/
theorem Realizes.ae_tendsto (h : Realizes A W β) (c : Patch n Y) :
    ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → ∀ v : Coord n,
      Tendsto (fun i => coefficient A c v (W i) z) atTop (𝓝 (β c z v)) := by
  let : LocallyCompactSpace c.dom := c.openDom.locallyCompactSpace
  have hs : IsSigmaCompact c.dom := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hcover⟩ := hs
  have hsub (i : ℕ) : K i ⊆ c.dom := hcover ▸ subset_iUnion K i
  have hh (i : ℕ) := (ae_restrict_iff' (hK i).measurableSet).mp
    (h c (K i) (hK i) (hsub i)).1
  filter_upwards [ae_all_iff.mpr hh] with z hz
  intro hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ i, K i by rwa [hcover])
  exact hz i hi

private lemma memLp_smul_delta {μ : Measure (Coord n)} {g : Coord n → ℝ}
    (hg : MemLp g 2 μ) (i : Idx n) :
    MemLp (fun x => g x • delta i) 2 μ := by
  let L : ℝ →L[ℝ] Covector n := ContinuousLinearMap.toSpanSingleton ℝ (delta i)
  have hm := L.comp_memLp (hg.toLp g)
  have he : L ∘ (hg.toLp g : Coord n → ℝ) =ᵐ[μ] (fun x => g x • delta i) := by
    filter_upwards [hg.coeFn_toLp] with x hx
    exact congrArg L hx
  exact hm.ae_eq he

private lemma covector_expansion (ℓ : Covector n) :
    (∑ i : Idx n, ℓ (realFrame n i) • delta i) = ℓ := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : ∑ i : Idx n, delta i v • realFrame n i = v := (realFrame n).sum_repr v
  have he := congrArg ℓ hv
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simp only [sum_apply,smul_apply,smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)) he

/-- The components of a covector in the fixed real frame reconstruct it by
a finite sum in the normed dual. No dimensional lower bound is needed. -/
theorem Realizes.memLp (h : Realizes A W β) (c : Patch n Y)
    (K : Set (Coord n)) (hk : IsCompact K) (hi : K ⊆ c.dom) :
    MemLp (β c) 2 ((chartLebesgue n).restrict K) := by
  let g (i : Idx n) (x : Coord n) := β c x (realFrame n i) • delta i
  have hg (i : Idx n) : MemLp (g i) 2 ((chartLebesgue n).restrict K) :=
    memLp_smul_delta ((h c K hk hi).2 (realFrame n i)).1 i
  have hm := memLp_finsetSum Finset.univ (f := g) (fun i _ => hg i)
  exact hm.ae_eq (ae_of_all _ (fun x => covector_expansion (β c x)))

/-- A simultaneous almost-everywhere limit of contractions still obeys
the covector transformation law. -/
theorem Realizes.compatible [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (h : Realizes A W β) (hA : Kahler A) : Compatible β := by
  intro c d _ _
  filter_upwards [h.ae_tendsto c,ae_changeParam c d (h.ae_tendsto d)] with x hc hd
  intro hx hy v
  obtain ⟨hz,hg,he⟩ := transition_data c d hx hy
  have h₁ := hd hx hy (fderiv ℝ (changeParam c d) x v)
  refine tendsto_nhds_unique h₁ ((hc hx v).congr' ?_)
  refine Eventually.of_forall fun i => ?_
  dsimp only [coefficient]
  rw [hA.2 c d x _ hx hz hg he,(W i).property.1 c d x _ hx hz hg he]

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
