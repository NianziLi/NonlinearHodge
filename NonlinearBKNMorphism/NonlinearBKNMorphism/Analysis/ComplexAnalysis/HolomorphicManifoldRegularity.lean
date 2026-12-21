import NonlinearBKNMorphism.Geometry.ComplexBundles.SubmersionAtlas
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

/-! # Complex regularity in holomorphic manifold charts -/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.Submersion

universe u
variable {E B V X S : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] in
/-- Holomorphic manifold maps are C¹ when holomorphic coordinate functions
on open normed spaces have this regularity. -/
theorem contMDiff_of_open_regularity
    (regular : ∀ (W : Set E) (g : E → B), IsOpen W → DifferentiableOn ℂ g W →
      ContDiffOn ℂ 1 g W)
    {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,B) 1 f := by
  intro x
  let u := chartAt E x
  let b := chartAt B (f x)
  let g : E → B := b ∘ f ∘ u.symm
  let W := u.target ∩ u.symm ⁻¹' (f ⁻¹' b.source)
  have ow : IsOpen W := u.isOpen_inter_preimage_symm (b.open_source.preimage hf.continuous)
  have hx : u x ∈ W := by
    refine ⟨u.map_source (mem_chart_source E x), ?_⟩
    change f (u.symm (u x)) ∈ b.source
    rw [u.left_inv (mem_chart_source E x)]
    exact mem_chart_source B (f x)
  have d : DifferentiableOn ℂ g W := by
    intro y hy
    have du := (mdifferentiable_chart (I := 𝓘(ℂ,E)) x).mdifferentiableAt_symm hy.1
    have db := (mdifferentiable_chart (I := 𝓘(ℂ,B)) (f x)).mdifferentiableAt hy.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((db.comp _ (hf (u.symm y))).comp y du)).differentiableWithinAt
  have h := ((regular W g ow d).contDiffAt (ow.mem_nhds hx)).contDiffWithinAt
    (s := range 𝓘(ℂ,E))
  exact contMDiffAt_iff.mpr ⟨(hf x).continuousAt, by simpa [g, u, b, mfld_simps] using h⟩

/-- Every holomorphic submersion admits an adapted atlas. The charts,
their inverse differentiability and the continuously varying first
derivatives needed for the inverse function theorem are all constructed. -/
theorem holomorphic_submersion_atlas_with_base {f : X → S}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ (U : CoverDolbeault.OpenCover X X) (k : AdaptedFrames.Atlas (E := E) (B := B) f U V),
      k.InverseHolomorphic ∧ ∀ i, k.base i = chartAt B (f i) := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  letI := NormedSpace.restrictScalars ℝ ℂ B
  apply exists_adapted_atlas_with_base _ surj dim
  exact contMDiff_of_open_regularity (fun _ _ o d =>
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex o d).of_le (by simp)) hf

/-- The resulting adapted atlas with invertible holomorphic chart maps. -/
theorem holomorphic_submersion_atlas {f : X → S}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ (U : CoverDolbeault.OpenCover X X) (k : AdaptedFrames.Atlas (E := E) (B := B) f U V),
      k.InverseHolomorphic := by
  obtain ⟨U,k,hinv,_⟩ := holomorphic_submersion_atlas_with_base hf surj dim
  exact ⟨U,k,hinv⟩

/-- Specialization with the standard complex space of the relative dimension. -/
theorem holomorphic_submersion_standard_atlas {f : X → S}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ)), k.InverseHolomorphic :=
  holomorphic_submersion_atlas hf surj (by simp)

/-- The standard vertical model and the original base charts. -/
theorem holomorphic_submersion_standard_atlas_with_base {f : X → S}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ)), k.InverseHolomorphic ∧
        ∀ i, k.base i = chartAt B (f i) :=
  holomorphic_submersion_atlas_with_base hf surj (by simp)

end NonlinearHodge.PaperGeometry.Submersion
