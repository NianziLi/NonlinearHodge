import NonlinearBKNMorphism.Geometry.Correspondence.PathReduction
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Regularity of the structure group action

Definition 5.20 tests the matrix presentation against holomorphic
families on open subsets of finite-dimensional complex coordinate
spaces. Transport that test through a finite basis of the parameter
manifold's model, then apply it to the product of the group with the
fiber and to inverse orbit maps.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)


/-- The family test works for arbitrary finite-dimensional complex
parameter manifolds, including the product of the group and the fiber. -/
theorem actionFamilyHol {F M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ,F) 1 M]
    {g : M → G} {y : M → Y}
    (hg : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,Slot L.G.n → ℂ) (L.G.coord ∘ g))
    (hy : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,V) y) :
    MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,V) (fun m => g m • y m) := by
  intro m
  let d := Module.finrank ℂ F
  let A : F ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ F).equivFun.toContinuousLinearEquiv
  let c := chartAt F m
  let U := A.symm ⁻¹' c.target
  let p : (Fin d → ℂ) → M := c.symm ∘ A.symm
  have ho : IsOpen U := c.open_target.preimage A.symm.continuous
  have hp (t) (ht : t ∈ U) : MDifferentiableAt 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,F) p t :=
    ((mdifferentiable_chart (I := 𝓘(ℂ,F)) m).symm.mdifferentiableAt ht).comp
      t (A.symm.differentiableAt.mdifferentiableAt)
  have hx : m ∈ c.source := mem_chart_source _ _
  have ht : A (c m) ∈ U := by
    change A.symm (A (c m)) ∈ c.target
    rw [A.symm_apply_apply]
    exact c.map_source hx
  have h := L.holomorphic d U ho (g ∘ p) (y ∘ p)
    (fun t h => ((hg (p t)).comp t (hp t h)).differentiableAt.differentiableWithinAt)
    (fun t h => ((hy (p t)).comp t (hp t h)).mdifferentiableWithinAt)
  have hc := (mdifferentiable_chart (I := 𝓘(ℂ,F)) m).mdifferentiableAt hx
  have hd := (A.differentiableAt.mdifferentiableAt).comp m hc
  apply ((h.mdifferentiableAt (ho.mem_nhds ht)).comp m hd).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with z hz
  change g z • y z = g (p (A (c z))) • y (p (A (c z)))
  simp only [p,Function.comp_apply,A.symm_apply_apply,c.left_inv hz]


variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [IsManifold 𝓘(ℂ,E) 1 L.G.Points]
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Slot L.G.n → ℂ) L.G.coord)

include hcoord

/-- Inversion exchanges the two blocks of the affine coordinates. This
uses no assumption about the Lie group structure of the matrix subgroup. -/
theorem inverseOrbitHol (y : Y) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y) := by
  let σ : (Slot L.G.n → ℂ) → Slot L.G.n → ℂ := fun a i => a (!i.1,i.2)
  have hd : Differentiable ℂ σ :=
    differentiable_pi.mpr fun i => differentiable_apply (!i.1,i.2)
  have he : L.G.coord ∘ (fun g : G => g⁻¹) = σ ∘ L.G.coord := by
    funext g
    funext i
    obtain ⟨b,i,j⟩ := i
    cases b <;> simp [σ,ReductiveGroup.coord,entries]
  apply actionFamilyHol L (g := fun g : G => g⁻¹) (y := fun _ => y)
  · rw [he]
    exact hd.mdifferentiable.comp hcoord
  · exact mdifferentiable_const

theorem jointActionHol :
    MDifferentiable (𝓘(ℂ,E).prod 𝓘(ℂ,V)) 𝓘(ℂ,V) (fun p : G × Y => p.1 • p.2) := by
  let _ : ChartedSpace (E × V) (G × Y) := prodChartedSpace E G V Y
  let _ : IsManifold 𝓘(ℂ,E × V) 1 (G × Y) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℂ,E).prod 𝓘(ℂ,V)) 1 (G × Y))
  rw [← modelWithCornersSelf_prod]
  apply actionFamilyHol L (g := Prod.fst) (y := Prod.snd)
  · rw [modelWithCornersSelf_prod]
    exact hcoord.comp mdifferentiable_fst
  · rw [modelWithCornersSelf_prod]
    exact mdifferentiable_snd

theorem smoothGroupAction :
    ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G Y := by
  let _ : ChartedSpace (E × V) (G × Y) := prodChartedSpace E G V Y
  let _ : IsManifold 𝓘(ℂ,E × V) 1 (G × Y) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℂ,E).prod 𝓘(ℂ,V)) 1 (G × Y))
  constructor
  have h := jointActionHol L hcoord
  rw [← modelWithCornersSelf_prod] at h ⊢
  exact real_smooth h


/-- Restrict the smooth action along a smooth inclusion. In particular
this applies to the stabilizer of the reference tensor. -/
theorem smoothSubgroupAction {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (H : Subgroup L.G.Points) [TopologicalSpace H] [ChartedSpace D H]
    (hH : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (fun h : H => (h : L.G.Points))) :
    ContMDiffSMul 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ H Y := by
  let _ := smoothGroupAction L hcoord
  constructor
  have h₁ : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞
      (fun p : H × Y => (p.1 : L.G.Points)) := hH.comp contMDiff_fst
  exact h₁.smul contMDiff_snd

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
