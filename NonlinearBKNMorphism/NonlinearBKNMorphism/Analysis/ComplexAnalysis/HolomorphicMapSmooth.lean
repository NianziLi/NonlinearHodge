import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.HolomorphicManifoldRegularity

/-! # Regularity of holomorphic maps between finite-dimensional complex manifolds -/

noncomputable section
open Set Filter
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ComplexManifold

universe u
variable {X Y : ComplexManifold.{u}}

/-- Complex differentiability gives smoothness of all orders in complex charts. -/
theorem HolomorphicMap.contMDiff_of_open_regularity {n : WithTop ℕ∞}
    (regular : ∀ (W : Set X.model) (g : X.model → Y.model), IsOpen W → DifferentiableOn ℂ g W → ContDiffOn ℂ n g W)
    (f : HolomorphicMap X Y) :
    ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) n f := by
  intro x
  let u := chartAt X.model x
  let b := chartAt Y.model (f x)
  let g : X.model → Y.model := b ∘ f ∘ u.symm
  let W := u.target ∩ u.symm ⁻¹' (f ⁻¹' b.source)
  have ow : IsOpen W := u.isOpen_inter_preimage_symm (b.open_source.preimage f.holomorphic.continuous)
  have hx : u x ∈ W := by
    refine ⟨u.map_source (mem_chart_source X.model x), ?_⟩
    change f (u.symm (u x)) ∈ b.source
    rw [u.left_inv (mem_chart_source X.model x)]
    exact mem_chart_source Y.model (f x)
  have d : DifferentiableOn ℂ g W := by
    intro y hy
    have du := (mdifferentiable_chart (I := 𝓘(ℂ,X.model)) x).mdifferentiableAt_symm hy.1
    have db := (mdifferentiable_chart (I := 𝓘(ℂ,Y.model)) (f x)).mdifferentiableAt hy.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((db.comp _ (f.holomorphic (u.symm y))).comp y du)).differentiableWithinAt
  have h := ((regular W g ow d).contDiffAt
    (ow.mem_nhds hx)).contDiffWithinAt (s := range 𝓘(ℂ,X.model))
  exact contMDiffAt_iff.mpr ⟨(f.holomorphic x).continuousAt, by simpa [g,u,b,mfld_simps] using h⟩

/-- Finite-dimensional complex differentiability suffices for all finite
orders of differentiability in the manifold charts. -/
theorem HolomorphicMap.contMDiff_infty (f : HolomorphicMap X Y) :
    ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) ∞ f := by
  letI := NormedSpace.restrictScalars ℝ ℂ X.model
  letI := NormedSpace.restrictScalars ℝ ℂ Y.model
  exact f.contMDiff_of_open_regularity fun _ _ h d =>
    MultiComplexRegularity.differentiableOn_contDiffOn_complex h d

end NonlinearHodge.PaperGeometry.ComplexManifold
