import ComplexFiberBundle.Algebra.LieAlgebras.RealCoverCharts
import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalFormsTangent

noncomputable section
open Filter Topology ChartedSpace
open scoped Manifold
open ComplexFiberBundle.Algebra.LieAlgebras.Reductive
namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

local notation "IC" => 𝓘(ℂ,ℂ)
local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

/-- Express a one-dimensional complex manifold in scalar charts. Both
directions of the identity are holomorphic for the two model spaces. -/
theorem curveCharts_exists (B : ComplexManifold.{0}) (u : B.model ≃L[ℂ] ℂ) :
    ∃ _ : ChartedSpace ℂ B.carrier, IsManifold IC ⊤ B.carrier ∧
      MDifferentiable IC J(B) (id : B.carrier → B.carrier) ∧
      MDifferentiable J(B) IC (id : B.carrier → B.carrier) := by
  let a := fun x : B.carrier => chartAt B.model x
  let c := fun x => (a x).trans u.toHomeomorph.toOpenPartialHomeomorph
  have hc (x : B.carrier) : x ∈ (c x).source := ⟨mem_chart_source B.model x,Set.mem_univ _⟩
  have hd (x y : B.carrier) :
      ContDiffOn ℂ ⊤ ((c y) ∘ (c x).symm) ((c x).target ∩ (c x).symm ⁻¹' (c y).source) := by
    intro z hz
    have ha : u.symm z ∈ (a x).target := hz.1.2
    have hb : (a x).symm (u.symm z) ∈ (a y).source := hz.2.1
    have h1 := smoothChartInverse (𝕜 := ℂ) (n := ⊤) x ha
    have h2 := smoothChart (𝕜 := ℂ) (n := ⊤) y hb
    have h3 : ContDiffAt ℂ ⊤ ((a y) ∘ (a x).symm) (u.symm z) :=
      contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have h4 := h3.comp z (u.symm.contDiff.contDiffAt)
    exact (u.contDiff.contDiffAt.comp z h4).contDiffWithinAt
  let : ChartedSpace ℂ B.carrier := selectedCharts ℂ c hc
  have hm : IsManifold IC ⊤ B.carrier := selectedManifold c hc hd
  refine ⟨inferInstance,hm,?_,?_⟩
  · intro x
    have h : MDifferentiableAt IC IC (c x) x :=
      (smoothChart (𝕜 := ℂ) (n := ⊤) (E := ℂ) x (hc x)).mdifferentiableAt (by simp)
    have g : MDifferentiableAt IC J(B) u.symm (c x x) :=
      mdifferentiableAt_iff_differentiableAt.mpr u.symm.differentiableAt
    have hs : u.symm (c x x) ∈ (a x).target := by
      change u.symm (u (a x x)) ∈ (a x).target
      rw [u.symm_apply_apply]
      exact (a x).map_source (mem_chart_source _ _)
    have ha := (smoothChartInverse (𝕜 := ℂ) (n := ⊤) x hs).mdifferentiableAt (by simp)
    apply (ha.comp x (g.comp x h)).congr_of_eventuallyEq
    filter_upwards [(a x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    change y = (a x).symm (u.symm (u (a x y)))
    rw [u.symm_apply_apply,(a x).left_inv hy]
  · intro x
    have h : MDifferentiableAt J(B) J(B) (a x) x :=
      (smoothChart (𝕜 := ℂ) (n := ⊤) (E := B.model) x
        (mem_chart_source _ _)).mdifferentiableAt (by simp)
    have g : MDifferentiableAt J(B) IC u (a x x) :=
      mdifferentiableAt_iff_differentiableAt.mpr u.differentiableAt
    have hs : u (a x x) ∈ (c x).target := (c x).map_source (hc x)
    have ha := (smoothChartInverse (𝕜 := ℂ) (E := ℂ) (n := ⊤) x hs).mdifferentiableAt (by simp)
    apply (ha.comp x (g.comp x h)).congr_of_eventuallyEq
    filter_upwards [(c x).open_source.mem_nhds (hc x)] with y hy
    exact ((c x).left_inv hy).symm

theorem scalarCharts (B : ComplexManifold.{0}) (h : Module.finrank ℂ B.model = 1) :
    ∃ _ : ChartedSpace ℂ B.carrier, IsManifold IC ⊤ B.carrier ∧
      MDifferentiable IC J(B) (id : B.carrier → B.carrier) ∧
      MDifferentiable J(B) IC (id : B.carrier → B.carrier) := by
  have h' : Module.finrank ℂ B.model = Module.finrank ℂ ℂ := by simp [h]
  let u : B.model ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq B.model ℂ h'
  exact curveCharts_exists B u.toContinuousLinearEquiv

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
