import NonlinearBKNMorphism.Geometry.HodgeVariation.DifferentialRank
import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveTensors

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace DifferentialPeriod
open CurveTensor

theorem analytic_of_delta_zero (h : ComplexAtlas X) (p : ℤ) (f : ↥(forms X p 0))
    (hf : delta h p f = 0) (i x : X) (hx : x ∈ (chartAt ℂ i).source) :
    AnalyticAt ℂ (coeff p 0 f.val i) (chartAt ℂ i x) := by
  let e := chartAt ℂ i
  have hd (y : X) (hy : y ∈ e.source) :
      DifferentiableAt ℂ (coeff p 0 f.val i) (e y) := by
    have he : dbar (coeff p 0 f.val i) (e y) 1 = 0 := by
      rw [delta_at h p f i y hy,hf]
      simp [coeff]
    apply differentiableAt_of_dbar_eq_zero ((smooth p 0 f i y hy).differentiableAt (by simp))
    ext v
    have hv := antiPart_smul (fderiv ℝ (coeff p 0 f.val i) (e y)) v 1
    rw [smul_eq_mul,mul_one] at hv
    exact hv.trans (by rw [show antiPart (fderiv ℝ (coeff p 0 f.val i) (e y)) 1 = 0 from he,smul_zero]; rfl)
  have hD : DifferentiableOn ℂ (coeff p 0 f.val i) e.target := by
    intro z hz
    have hdz := hd _ (e.map_target hz)
    rw [e.right_inv hz] at hdz
    exact hdz.differentiableWithinAt
  exact hD.analyticAt (e.open_target.mem_nhds (e.map_source hx))

theorem differential_analytic (f : X → ℂ) (hf : f ∈ holomorphicDifferentials X)
    (i x : X) (hx : x ∈ (chartAt ℂ i).source) :
    AnalyticAt ℂ (coeff 1 0 f i) (chartAt ℂ i x) := by
  obtain ⟨ω,hω,he⟩ := hf
  apply (hω.1 i x hx).congr
  let e := chartAt ℂ i
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
  let y := e.symm z
  have htr : f y * change i y = ω i y := by
    rw [← he]
    exact hω.2 i y y (e.map_target hz) (mem_chart_source ℂ y)
  change ω i y = (change i y ^ (1:ℤ) * star (change i y) ^ (0:ℤ)) * f y
  rw [← htr,zpow_one,zpow_zero,mul_one,mul_comm]

theorem differential_of_kernel (h : ComplexAtlas X) (u : ↥(forms X 1 0))
    (he : delta h 1 u = 0) : u.val ∈ holomorphicDifferentials X := by
  let ω := fun i x => change i x * u.val x
  refine ⟨ω,⟨?_,?_⟩,?_⟩
  · intro i x hx
    apply (analytic_of_delta_zero h 1 u he i x hx).congr
    exact Eventually.of_forall fun z => by simp [coeff,ω]
  · intro i j x hi hj
    have ht : change j x * deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) =
        change i x :=
      jac_chain hi hj (h i j x hi hj) (h j x x hj (mem_chart_source ℂ x))
    dsimp only [ω]
    rw [← ht,mul_right_comm]
  · intro x
    simp [ω]

theorem ker_delta_one (h : ComplexAtlas X) (f : X → ℂ) :
    f ∈ holomorphicDifferentials X ↔
      ∃ u : ↥(forms X 1 0), delta h 1 u = 0 ∧ u.val = f := by
  constructor
  · intro hf
    have hs : f ∈ forms X 1 0 := by
      intro i x hx
      exact (differential_analytic f hf i x hx).contDiffAt.restrict_scalars ℝ
    refine ⟨⟨f,hs⟩,?_,rfl⟩
    apply Subtype.ext
    funext x
    change dbar (coeff 1 0 f x) (chartAt ℂ x x) 1 = 0
    rw [dbar_eq_zero_of_differentiableAt
      (differential_analytic f hf x x (mem_chart_source ℂ x)).differentiableAt]
    rfl
  · rintro ⟨u,he,rfl⟩
    exact differential_of_kernel h u he

def kernelEquiv (h : ComplexAtlas X) :
    ↥(LinearMap.ker (delta h 1)) ≃ₗ[ℂ] ↥(holomorphicDifferentials X) := by
  let A : ↥(LinearMap.ker (delta h 1)) →ₗ[ℂ] ↥(holomorphicDifferentials X) :=
    { toFun := fun v => ⟨v.val.val,differential_of_kernel h v.val v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective A
  constructor
  · intro a b e
    exact Subtype.ext (Subtype.ext (congrArg (fun v : ↥(holomorphicDifferentials X) => v.val) e))
  · intro f
    obtain ⟨u,he,hu⟩ := (ker_delta_one h f.val).mp f.property
    exact ⟨⟨u,he⟩,Subtype.ext hu⟩

theorem kernel_one_rank [T2Space X] [CompactSpace X] {g : ℕ} (h : ComplexAtlas X)
    (hg : HasGenus X g) :
    FiniteDimensional ℂ ↥(LinearMap.ker (delta h 1)) ∧
      Module.finrank ℂ ↥(LinearMap.ker (delta h 1)) = g := by
  obtain ⟨hf,hr⟩ := holomorphicDifferentials_rank h hg
  let e := kernelEquiv h
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,e.finrank_eq.trans hr⟩

end DifferentialPeriod
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
