import ComplexFiberBundle.Geometry.AtiyahClass.FullDolbeaultComparison

/-! # Proposition 2.21. Independence of the mixed curvature class -/

noncomputable section

open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Submersion
open NonlinearHodge.PaperGeometry.SplittingCochains

namespace NzLean.ComplexGeometry

universe u

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Any two relatively holomorphic (1,0)-connections give the same mixed
curvature class in the intrinsic tensor-coefficient sheaf cohomology.
The conjugate slot of a pure splitting stores the conjugate of its (0,1)
block, so the given smooth splitting can fill both slots. -/
theorem mixedCurvatureClass_independent
    {E B X S : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    let k := submersionAtlas hf surj
    let hk := submersionAtlas_inverseHolomorphic hf surj
    let C := k.exteriorCalculus hk
    ∀ d₁ d₂ : SmoothConnection (E := E) (B := B) (f := f) C.smoothHom,
      let n₁ : C.PureConnection := ⟨d₁, d₁⟩
      let n₂ : C.PureConnection := ⟨d₂, d₂⟩
      ∀ (r₁ : C.RelativelyHolomorphic n₁) (r₂ : C.RelativelyHolomorphic n₂),
        k.toIntrinsicTensorH1 hk (k.exteriorDolbeaultTensorClass hk
          (GlobalDolbeault.classOf C.dbar (C.mixedRepresentative n₁ r₁))) =
        k.toIntrinsicTensorH1 hk (k.exteriorDolbeaultTensorClass hk
          (GlobalDolbeault.classOf C.dbar (C.mixedRepresentative n₂ r₂))) := by
  let := NormedSpace.restrictScalars ℝ ℂ B
  dsimp only
  intro d₁ d₂ r₁ r₂
  have h₁ := ((theorem_3_5_fullDolbeault hf surj ⟨d₁, d₁⟩).2.2 r₁).2.2
  have h₂ := ((theorem_3_5_fullDolbeault hf surj ⟨d₂, d₂⟩).2.2 r₂).2.2
  exact h₁.symm.trans h₂

end NzLean.ComplexGeometry
