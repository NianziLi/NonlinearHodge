import ComplexFiberBundle.Geometry.HodgeVariation.GeometricLayerComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {forget : X → Y} {r : Plots Y} {x y : X}

namespace ChartFamily
variable {X' Y' : Type*} [TopologicalSpace X'] {forget' : X' → Y'}
    {s : Plots Y'} (A : ChartFamily forget r) (B : ChartFamily forget' s)


variable {A B}

theorem Analytic.layer_unique {f : X ≃ X'} (hf : A.Analytic B f)
    (hg : B.Analytic A f.symm) {i j : ℕ} (hx : x ∈ A.layer i) (hy : x ∈ A.layer j) : i = j := by
  obtain ⟨D,q,hq⟩ := B.cover (f x)
  obtain ⟨C,hC,p,hp⟩ := hx
  obtain ⟨C',hC',p',hp'⟩ := hy
  have u := hf.same_dimension hg ((congrArg f hp).trans hq.symm)
  have v := hf.same_dimension hg ((congrArg f hp').trans hq.symm)
  exact hC.symm.trans (u.trans (v.symm.trans hC'))

theorem Analytic.layer_closed {f : X ≃ X'} (hf : A.Analytic B f)
    (hg : B.Analytic A f.symm) (n : ℕ) : IsClosed (A.layer n) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨m,hm⟩ := A.layer_cover x
  exact mem_of_superset ((A.layer_open m).mem_nhds hm) fun y hy hn =>
    hx (by rwa [← hf.layer_unique hg hy hn])

def layerDiffeomorph (H : X ≃ₜ X') (hf : A.Analytic B H.toEquiv)
    (hg : B.Analytic A H.toEquiv.symm) (n : ℕ) :
    letI := (A.realization n).charts
    letI := (B.realization n).charts
    Diffeomorph 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ↥(A.layer n) ↥(B.layer n) ω := by
  letI := (A.realization n).charts
  letI := (B.realization n).charts
  have h : ∀ x ∈ A.layer n, H.toEquiv x ∈ B.layer n :=
    fun x hx => (hf.layer_iff hg n x).mp hx
  have h' : ∀ y ∈ B.layer n, H.toEquiv.symm y ∈ A.layer n :=
    fun y hy => (hg.layer_iff (f := H.toEquiv.symm) hf n y).mp hy
  exact {
    toEquiv := {
      toFun := A.restrict B H.toEquiv h
      invFun := B.restrict A H.toEquiv.symm h'
      left_inv := fun x => Subtype.ext (H.left_inv x.val)
      right_inv := fun y => Subtype.ext (H.right_inv y.val)
    }
    contMDiff_toFun := hf.restrict_smooth H.continuous h
    contMDiff_invFun := hg.restrict_smooth H.symm.continuous h'
  }

theorem layerDiffeomorph_apply (H : X ≃ₜ X') (hf : A.Analytic B H.toEquiv)
    (hg : B.Analytic A H.toEquiv.symm) (n : ℕ) (x : ↥(A.layer n)) :
    letI := (A.realization n).charts
    letI := (B.realization n).charts
    ((layerDiffeomorph H hf hg n) x).val = H x.val := rfl

end ChartFamily
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end