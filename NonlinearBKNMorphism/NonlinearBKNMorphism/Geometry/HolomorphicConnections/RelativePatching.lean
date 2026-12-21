import Mathlib.Geometry.Manifold.PartitionOfUnity
import NonlinearBKNMorphism.Cohomology.Dolbeault.AnalyticResolution
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.SplittingCochains

/-! # Patching horizontal lifts with a partition on the base

The sum only uses indices active on the base fiber. It remains a right
inverse, and every holomorphic fiber coefficient is combined with constant
weights along that fiber.
-/

noncomputable section

open scoped Manifold BigOperators
open TopologicalSpace

namespace NonlinearHodge.PaperGeometry.RelativePatching

universe u v
variable {X S E B : Type u} {ι : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  (f : X → S)
  (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,B) S Set.univ)

local notation "df" => TangentSequence.projection (E := E) (B := B) f

def weighted (a : ∀ (_ : ι) (x : X), TangentSpace 𝓘(ℂ,B) (f x) →ₗ[ℂ] TangentSpace 𝓘(ℂ,E) x)
    (x : X) : TangentSpace 𝓘(ℂ,B) (f x) →ₗ[ℂ] TangentSpace 𝓘(ℂ,E) x :=
  ∑ i ∈ ρ.finsupport (f x), (ρ i (f x) : ℂ) • a i x

/-- Only the active local splittings need satisfy the right inverse law. -/
theorem weighted_rightInverse
    (a : ∀ (_ : ι) (x : X), TangentSpace 𝓘(ℂ,B) (f x) →ₗ[ℂ] TangentSpace 𝓘(ℂ,E) x)
    (ha : ∀ x i, i ∈ ρ.finsupport (f x) → ∀ v, df x (a i x v) = v)
    (x : X) (v : TangentSpace 𝓘(ℂ,B) (f x)) :
    df x (weighted f ρ a x v) = v := by
  have sum : ∑ i ∈ ρ.finsupport (f x), (ρ i (f x) : ℂ) = 1 := by
    exact_mod_cast ρ.sum_finsupport (f x) (Set.mem_univ (f x))
  unfold weighted
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul]
  calc
    _ = ∑ i ∈ ρ.finsupport (f x), (ρ i (f x) : ℂ) • v := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ha x i hi v]
    _ = v := by rw [← Finset.sum_smul, sum, one_smul]

def horizontalLift
    (a : ∀ (_ : ι) (x : X), TangentSpace 𝓘(ℂ,B) (f x) →ₗ[ℂ] TangentSpace 𝓘(ℂ,E) x)
    (ha : ∀ x i, i ∈ ρ.finsupport (f x) → ∀ v, df x (a i x v) = v)
    (x : X) : TangentSequence.HorizontalLift (E := E) (B := B) f x :=
  ⟨weighted f ρ a x, weighted_rightInverse f ρ a ha x⟩

open Filter CoverDolbeault SplittingCochains
open scoped Topology

variable {M : Forms (Ambient (E := E) (B := B) f)}

/-- After the scaled local sections are extended smoothly across their
support boundaries, local finiteness of the base partition gives smoothness
of the patched section. -/
theorem weighted_regular (continuous : Continuous f)
    (localSmooth : AnalyticResolution.Local (X := TopCat.of X) M)
    (a : ∀ (_ : ι) (x : X), TangentSpace 𝓘(ℂ,B) (f x) →ₗ[ℂ] TangentSpace 𝓘(ℂ,E) x)
    (ha : ∀ i : ι, (fun x : (⊤ : Opens X) => (ρ i (f x.val) : ℂ) • a i x.val) ∈
      M.regular ⊤) : (fun x : (⊤ : Opens X) => weighted f ρ a x.val) ∈ M.regular ⊤ := by
  classical
  apply localSmooth
  intro x
  have hh := (continuous.continuousAt : Tendsto f (𝓝 x.val) (𝓝 (f x.val))).eventually
    (ρ.eventually_finsupport_subset (f x.val))
  obtain ⟨J, hJ, openJ, hx⟩ := mem_nhds_iff.mp hh
  let O : Opens X := ⟨J, openJ⟩
  refine ⟨O, hx, le_top, ?_⟩
  let I := ρ.fintsupport (f x.val)
  have hs (y : O) : weighted f ρ a y.val =
      ∑ i ∈ I, (ρ i (f y.val) : ℂ) • a i y.val := by
    unfold weighted
    apply Finset.sum_subset (hJ y.property)
    intro i _ hi
    have hz : ρ i (f y.val) = 0 := by
      simpa only [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support,
        not_not] using hi
    rw [hz, Complex.ofReal_zero, zero_smul]
  have eq : restrictFn (F := Ambient (E := E) (B := B) f) (show O ≤ ⊤ from le_top)
      (fun x : (⊤ : Opens X) => weighted f ρ a x.val) =
      ∑ i ∈ I, fun y : O => (ρ i (f y.val) : ℂ) • a i y.val := by
    funext y
    rw [Finset.sum_apply]
    exact hs y
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  exact M.restrict_mem (show O ≤ ⊤ from le_top) _ (ha i)


variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

omit [NormedSpace ℂ B] in
/-- The same weights are constant in the vertical argument. Thus the
patched coefficient is complex-differentiable along the fiber. -/
theorem differentiableAt_weighted_fiber (s : S) (a : ι → Y → W) (y : Y)
    (hol : ∀ i ∈ ρ.finsupport s, DifferentiableAt ℂ (a i) y) :
    DifferentiableAt ℂ (fun z => ∑ i ∈ ρ.finsupport s, (ρ i s : ℂ) • a i z) y := by
  exact DifferentiableAt.fun_sum (fun i hi => (hol i hi).const_smul (ρ i s : ℂ))

omit [NormedSpace ℂ B] in
/-- Mathlib supplies the smooth subordinate partition used for patching.
The real smooth atlas on the base is part of the input. -/
theorem exists_base_partition [FiniteDimensional ℝ B] [T2Space S] [SigmaCompactSpace S]
    [IsManifold 𝓘(ℝ,B) ⊤ S] (U : ι → Opens S) (cover : ∀ s : S, ∃ i, s ∈ U i) :
    ∃ τ : SmoothPartitionOfUnity ι 𝓘(ℝ,B) S Set.univ, τ.IsSubordinate (fun i => (U i : Set S)) :=
  SmoothPartitionOfUnity.exists_isSubordinate _ isClosed_univ _ (fun i => (U i).isOpen)
    (fun s _ => Set.mem_iUnion.mpr (cover s))

end NonlinearHodge.PaperGeometry.RelativePatching
