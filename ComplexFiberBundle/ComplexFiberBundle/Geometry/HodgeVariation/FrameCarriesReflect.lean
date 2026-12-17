import ComplexFiberBundle.Geometry.HodgeVariation.RechartedSobolev
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace FrameAtlas

variable {E' α : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {B : Atlas P E' S G α}

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem swapped (h : Compatible A B.c) : Compatible B A.c :=
  ⟨fun i a p ha hi => h.inverse a i p hi ha,
    fun i a p ha hi => h.forward a i p hi ha⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem forward_injective (h : Compatible A B.c) (i : ι) (a : α) (p : P)
    (hi : p ∈ (A.c i).source) (ha : p ∈ (B.c a).source) :
    Function.Injective (fderiv ℝ ((B.c a) ∘ (A.c i).symm) (A.c i p)) := by
  have he := reverseDerivative (B := A) (swapped (B := B) h) a i ((A.c i).map_source hi)
    (by rw [(A.c i).left_inv hi]; exact ha)
  dsimp only at he
  rw [(A.c i).left_inv hi] at he
  exact Function.LeftInverse.injective he

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Carries.symm {u : FixedTensor ι E Z} {w : FixedTensor α E' Z}
    (hu : Carries A B u w) (h : Compatible A B.c) :
    Carries B A w u := by
  intro p a i ha hi R y
  let T := fderiv ℝ ((B.c a) ∘ (A.c i).symm) (A.c i p)
  have he : ∀ v, T (R v) = v := by
    have he' := reverseDerivative (B := B) h i a ((B.c a).map_source ha)
      (by rw [(B.c a).left_inv ha]; exact hi)
    dsimp only at he'
    rw [(B.c a).left_inv ha] at he'
    exact he'
  obtain ⟨h₁,h₂⟩ := hu p i a hi ha (R y)
  change T _ = w.J a _ (T (R y)) at h₁
  change w.Φ a _ (T (R y)) = _ at h₂
  rw [he y] at h₁ h₂
  exact ⟨forward_injective (B := B) h i a p hi ha ((he _).trans h₁.symm),h₂.symm⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Carries.reflect {u v : FixedTensor ι E Z} {w w' : FixedTensor α E' Z}
    (h : Compatible A B.c) (hu : Carries A B u w) (hv : Carries A B v w')
    (he : ∀ a y, y ∈ (B.c a).target → w.J a y = w'.J a y ∧ w.Φ a y = w'.Φ a y) :
    ∀ i x, x ∈ (A.c i).target → u.J i x = v.J i x ∧ u.Φ i x = v.Φ i x := by
  intro i x hx
  let p := (A.c i).symm x
  obtain ⟨a,ha⟩ := B.cover p
  have hi : p ∈ (A.c i).source := (A.c i).map_target hx
  have h₀ : A.c i p = x := (A.c i).right_inv hx
  obtain ⟨h₁,h₂⟩ := he a _ ((B.c a).map_source ha)
  rw [← h₀]
  constructor
  · apply ContinuousLinearMap.ext
    intro y
    apply forward_injective (B := B) h i a p hi ha
    rw [(hu p i a hi ha y).1,(hv p i a hi ha y).1,h₁]
  · apply ContinuousLinearMap.ext
    intro y
    rw [← (hu p i a hi ha y).2,← (hv p i a hi ha y).2,h₂]

end FrameAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
