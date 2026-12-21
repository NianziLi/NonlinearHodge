import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothScalarClosure
import NonlinearBKNMorphism.Geometry.ComplexBundles.PartitionContraction

/-! # Smooth subordinate weights on the underlying real manifold -/

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.SmoothWeights

open CoverDolbeault

universe u v w
variable {X E : Type u} {ι : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) 1 X] [T2Space X] [SigmaCompactSpace X]

/-- Every open cover admits smooth real partition weights whose closed supports
are contained in the original opens. The complex atlas supplies the real smooth atlas. -/
theorem exists_subordinate (U : OpenCover X ι) :
    ∃ ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,E) X Set.univ,
      ρ.IsSubordinate (fun i => (U.U i : Set X)) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : IsManifold 𝓘(ℝ,E) ∞ X := Submersion.underlyingRealManifold
  exact SmoothPartitionOfUnity.exists_isSubordinate _ isClosed_univ _
    (fun i => (U.U i).isOpen) (fun x _ => Set.mem_iUnion.mpr (U.covers x))

/-- A sheaf of submodules closed under smooth scalar functions is closed under
all the weights of a single subordinate partition, for every open cover. -/
theorem exists_regularPartition {F : X → Type w} [∀ x, AddCommGroup (F x)]
    [∀ x, Module ℂ (F x)] (P : Forms F) (U : OpenCover X ι)
    (mul : ∀ (g : X → ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ g →
      ∀ (O : Opens X) (s : Section P O),
        (fun x : O => (g x.val : ℂ) • s.val x) ∈ P.regular O) :
    ∃ ρ : PartitionOfUnity ι X Set.univ,
      ρ.IsSubordinate (fun i => (U.U i : Set X)) ∧
      ∀ (i : ι) (O : Opens X) (s : Section P O),
        (fun x : O => (ρ i x.val : ℂ) • s.val x) ∈ P.regular O := by
  obtain ⟨ρ, hρ⟩ := exists_subordinate (E := E) U
  exact ⟨ρ.toPartitionOfUnity, hρ.toPartitionOfUnity, fun i =>
    mul (ρ i) (ρ i).contMDiff⟩

end NonlinearHodge.PaperGeometry.SmoothWeights

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains

universe u v
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

/-- A smooth real function composed with the inverse of an adapted holomorphic
chart is a smooth scalar in that chart. -/
theorem smoothRealWeight_in_chart (hinv : k.InverseHolomorphic) (g : X → ℝ)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ g) (i : ι) {x : X} (hx : x ∈ U.U i) :
    ContDiffAt ℝ ∞ (fun z => g ((k.chart i).symm z)) (k.chart i x) := by
  let c := k.chart i
  have hs : x ∈ c.source := (k.source i).symm ▸ hx
  have dec : ∀ w ∈ c.target, MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,E) c.symm w := by
    intro w hw
    have hu : c.symm w ∈ U.U i := by
      change c.symm w ∈ (U.U i : Set X)
      rw [← k.source i]
      exact c.map_target hw
    have hh := hinv i ⟨_,hu⟩
    change MDifferentiableAt _ _ c.symm (c (c.symm w)) at hh
    rwa [c.right_inv hw] at hh
  have inv := Submersion.smoothAt_of_holomorphicCoordinate c.open_target dec _ (c.map_source hs)
  exact contMDiffAt_iff_contDiffAt.mp (hg.contMDiffAt.comp _ inv)


local notation "Vert" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms

/-- On an arbitrary open cover, the smooth vertical Hom coefficients admit
subordinate partition weights preserving all regular sections. -/
theorem exists_verticalSmoothHom_regularPartition [T2Space X] [SigmaCompactSpace X]
    {κ : Type v} (W : OpenCover X κ) (hinv : k.InverseHolomorphic) :
    ∃ ρ : PartitionOfUnity κ X Set.univ,
      ρ.IsSubordinate (fun i => (W.U i : Set X)) ∧
      PartitionContraction.WeightRegular (X := TopCat.of X) Vert ρ := by
  apply SmoothWeights.exists_regularPartition (E := E) Vert W
  intro g hg O s
  exact k.verticalSmoothHom_smul O s g
    (fun i x hx => k.smoothRealWeight_in_chart hinv g hg i hx)

/-- A smooth vertical Hom valued Čech one-cocycle on any open cover is
a coboundary. The cover need not be an adapted atlas. -/
theorem smoothVerticalCoboundary [T2Space X] [SigmaCompactSpace X]
    {κ : Type v} (W : OpenCover X κ) (hinv : k.InverseHolomorphic) (c : C1 Vert W)
    (hc : delta1 Vert W c = 0) : ∃ a : C0 Vert W, delta0 Vert W a = c := by
  obtain ⟨ρ, subord, mul⟩ := k.exists_verticalSmoothHom_regularPartition W hinv
  exact PartitionContraction.coboundary_of_cocycle (X := TopCat.of X) Vert W ρ subord
    k.verticalSmoothHom_local mul c hc

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
