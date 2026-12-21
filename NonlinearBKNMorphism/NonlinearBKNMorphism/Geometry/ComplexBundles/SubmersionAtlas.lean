import NonlinearBKNMorphism.Geometry.ComplexBundles.SubmersionChart
import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedDolbeaultLaw

/-! # Adapted holomorphic atlases for submersions of complex manifolds -/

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

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
/-- The holomorphic submersion theorem in the usual manifold charts. -/
theorem manifold_normal_form {f : X → S} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,B) 1 f)
    (x : X) (surj : Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ c : OpenPartialHomeomorph X (B × V), x ∈ c.source ∧
      (∀ y ∈ c.source, f y ∈ (chartAt B (f x)).source ∧ (c y).1 = chartAt B (f x) (f y)) ∧
      c.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) := by
  let b := chartAt B (f x)
  let u := chartAt E x
  let g : E → B := b ∘ f ∘ u.symm
  have hC : ContDiffAt ℂ 1 g (u x) := by
    simpa [g, b, u, mfld_simps, contDiffWithinAt_univ] using (contMDiffAt_iff.mp (hf x)).2
  let eX := tangentSpaceCastModel 𝓘(ℂ,E) x
  let eS := tangentSpaceCastModel 𝓘(ℂ,B) (f x)
  have hD : HasFDerivAt g (eS ∘L (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x) ∘L eX.symm) (u x) := by
    simpa [g, b, u, writtenInExtChartAt, mfld_simps] using
      ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have sg : Function.Surjective (fderiv ℂ g (u x)) := by
    rw [hD.fderiv]
    exact eS.surjective.comp (surj.comp eX.symm.surjective)
  obtain ⟨a, ha, hF, aD, aI⟩ := local_normal_form hC sg dim
  let e := u.trans a
  let D := f ⁻¹' b.source
  have oD : IsOpen D := b.open_source.preimage hf.continuous
  let c := e.restrOpen D oD
  have hc : x ∈ c.source := ⟨⟨mem_chart_source E x, ha⟩, mem_chart_source B (f x)⟩
  refine ⟨c, hc, ?_, ?_⟩
  · intro y hy
    have h := hF (u y)
    change (a (u y)).1 = b (f (u.symm (u y))) at h
    rw [u.left_inv hy.1.1] at h
    exact ⟨hy.2, h⟩
  · have hA : a.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ⟨fun y hy => (mdifferentiableAt_iff_differentiableAt.mpr (aD y hy)).mdifferentiableWithinAt,
        fun y hy => (mdifferentiableAt_iff_differentiableAt.mpr (aI y hy)).mdifferentiableWithinAt⟩
    have he : e.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,E)) x).trans hA
    exact ⟨fun y hy => (he.mdifferentiableAt hy.1).mdifferentiableWithinAt,
      fun y hy => (he.mdifferentiableAt_symm hy.1).mdifferentiableWithinAt⟩

omit [FiniteDimensional ℂ B] in
/-- Construct the adapted atlas from the manifold submersion hypotheses.
The fixed vertical model can be any space of the relative dimension. -/
theorem exists_adapted_atlas_with_base {f : X → S} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,B) 1 f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ (U : CoverDolbeault.OpenCover X X) (k : AdaptedFrames.Atlas (E := E) (B := B) f U V),
      k.InverseHolomorphic ∧ ∀ i, k.base i = chartAt B (f i) := by
  classical
  choose c hc hx hd using fun x => manifold_normal_form hf x (surj x) dim
  let U : CoverDolbeault.OpenCover X X :=
    ⟨fun x => ⟨(c x).source, (c x).open_source⟩, fun x => ⟨x, hc x⟩⟩
  let k := AdaptedFrames.Atlas.ofBiholomorphicCharts f U c (fun x => chartAt B (f x))
    (fun _ => rfl) (fun i y => (hx i y y.property).1) (fun i y => (hx i y y.property).2)
    hd (fun x => mdifferentiable_chart (f x))
  refine ⟨U, k, ?_, fun _ => rfl⟩
  intro i y
  have h := (hd i).mdifferentiableAt_symm ((c i).map_source y.property)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

omit [FiniteDimensional ℂ B] in
/-- Forget the formula for the base charts. -/
theorem exists_adapted_atlas {f : X → S} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,B) 1 f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ (U : CoverDolbeault.OpenCover X X) (k : AdaptedFrames.Atlas (E := E) (B := B) f U V),
      k.InverseHolomorphic := by
  obtain ⟨U,k,hinv,_⟩ := exists_adapted_atlas_with_base hf surj dim
  exact ⟨U,k,hinv⟩

end NonlinearHodge.PaperGeometry.Submersion
