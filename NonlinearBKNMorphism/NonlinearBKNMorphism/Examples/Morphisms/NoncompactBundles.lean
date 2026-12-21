import NonlinearBKNMorphism.Examples.Morphisms.NoncompactKahler
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# The flat but non-Higgs morphism of Example 6.13

The punctured-plane bundle and the projective-line bundle use the original
smooth trivialization and vertical Lie-bracket definitions. All morphism
equations are evaluated on the quotient by the bundle differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "C₁" => 𝓘(ℂ,ℂ)
local notation "C₂" => 𝓘(ℂ,ℂ × ℂ)
variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)
local notation "X" => Source q h₀ h₁

scoped instance sphereSecond : SecondCountableTopology Sphere :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ Sphere

scoped instance puncturedNonempty : Nonempty Punctured := ⟨⟨1,one_ne_zero⟩⟩

def puncturedChart : OpenPartialHomeomorph Punctured ℂ :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph Subtype.val isOpen_ne.isOpenEmbedding_subtypeVal

scoped instance puncturedCharts : ChartedSpace ℂ Punctured :=
  puncturedChart.singletonChartedSpace rfl

scoped instance puncturedReal : IsManifold R₁ ∞ Punctured :=
  puncturedChart.isManifold_singleton rfl

scoped instance puncturedComplex : IsManifold C₁ ∞ Punctured :=
  puncturedChart.isManifold_singleton rfl

private theorem sourceTrivial (s : Torus) :
    SmoothTrivialization (B := ℂ) (V := ℂ) (projection q h₀ h₁)
      (chartAt ℂ s).source (trivialization q h₀ h₁ (center s)) := by
  let c := chartAt ℂ s
  let g := chart q h₀ h₁ (center s)
  have ha : g ∈ IsManifold.maximalAtlas R₂ ∞ X :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self _)
  refine ⟨c.open_source,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · intro r y x hx
    have hp := ((contMDiffOn_chart (I := R₁) (x := r) (n := ∞)).contMDiffAt
      ((chartAt ℂ r).open_source.mem_nhds hx.2.1)).comp x (projection_smooth q h₀ h₁ ℝ x)
    have hg : ContMDiffAt R₂ R₂ ∞ g x :=
      (contMDiffOn_of_mem_maximalAtlas ha).contMDiffAt
          (g.open_source.mem_nhds hx.1)
    have hf : ContMDiffAt R₂ R₁ ∞ (Prod.snd ∘ g) x :=
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd).comp x hg
    exact (hp.prodMk_space hf).contMDiffWithinAt
  · intro r y w hw
    let a := chartAt ℂ r
    have hs : a.symm w.1 ∈ c.source := hw.2.2.1
    have hd := ((contMDiffOn_chart_symm (I := R₁) (x := r) (n := ∞)).contMDiffAt
      (a.open_target.mem_nhds hw.1)).comp w
        (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
    have hb := ((contMDiffOn_chart (I := R₁) (x := s) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds hs)).comp_of_eq hd rfl
    let j := fun z : ℂ × ℂ => (c (a.symm z.1),z.2)
    have hj : ContMDiffAt R₂ R₂ ∞ j w :=
      hb.prodMk_space (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
    have hn : w.2 ≠ 0 := by
      have he : ((chartAt ℂ y).symm w.2).val = w.2 := (chartAt ℂ y).right_inv hw.2.1
      rw [← he]
      exact ((chartAt ℂ y).symm w.2).property
    have ht : j w ∈ g.target := ⟨c.map_source hs,hn⟩
    have hg : ContMDiffAt R₂ R₂ ∞ g.symm (j w) :=
      (contMDiffOn_symm_of_mem_maximalAtlas ha).contMDiffAt
          (g.open_target.mem_nhds ht)
    apply (hg.comp w hj).contMDiffWithinAt.congr
    · intro z hz
      exact congrArg (fun b : ℂ => write q h₀ h₁ (c (a.symm z.1),b))
        ((chartAt ℂ y).right_inv hz.2.1)
    · exact congrArg (fun b : ℂ => write q h₀ h₁ (c (a.symm w.1),b))
        ((chartAt ℂ y).right_inv hw.2.1)

private theorem targetTrivial :
    SmoothTrivialization (B := ℂ) (V := ℂ) (@Prod.fst Torus Sphere)
      Set.univ (OpenPartialHomeomorph.refl Target) := by
  refine ⟨isOpen_univ,rfl,by simp,fun _ _ => rfl,?_,?_⟩
  · intro s y
    exact (contMDiffOn_chart (I := R₂) (n := ∞) (x := (s,y))).mono fun _ hx => hx.2
  · intro s y
    exact (contMDiffOn_chart_symm (I := R₂) (n := ∞) (x := (s,y))).mono
      fun _ hx => ⟨hx.1,hx.2.1⟩

/-- The smooth locally trivial bundle with fiber the punctured plane. -/
def sourceBundle : ComplexFiberBundleOver ℂ ℂ X Torus Punctured :=
  Suspension.HolomorphicSubmersion.bundle (projection q h₀ h₁)
    ((projection_smooth q h₀ h₁ ℂ).mdifferentiable (by simp))
    (projection_surjective q h₀ h₁) (projection_smooth q h₀ h₁ ℝ)
    (fun s => ⟨_,_,mem_chart_source _ _,sourceTrivial q h₀ h₁ s⟩)

/-- The smooth projective-line product with its standard vertical complex structure. -/
def targetBundle : ComplexFiberBundleOver ℂ ℂ Target Torus Sphere :=
  Suspension.HolomorphicSubmersion.bundle (@Prod.fst Torus Sphere)
    (by rw [modelWithCornersSelf_prod]; exact mdifferentiable_fst)
    (fun s => ⟨(s,OnePoint.infty),rfl⟩)
    productConnection.smoothProjection
    (fun s => ⟨_,_,Set.mem_univ _,targetTrivial⟩)

/-- The descended map, as a smooth morphism in the sense of §6. -/
def descended : SmoothMorphism (sourceBundle q h₀ h₁) targetBundle where
  map := mapToProduct q h₀ h₁
  smooth := smooth_real_map q h₀ h₁
  «over» := rfl

def sourceHorizontal : Horizontal (sourceBundle q h₀ h₁) where
  lift := (connection q h₀ h₁).lift
  base := (connection q h₀ h₁).right

def targetHorizontal : Horizontal targetBundle where
  lift := productConnection.lift
  base := productConnection.right

/-- The actual product complex structure on the target. -/
def targetJ : TotalJ targetBundle where
  J := (Subfibrations.complexJ (ℂ × ℂ) Target).J
  square := (Subfibrations.complexJ (ℂ × ℂ) Target).sq
  vertical _ _ := rfl
  base x v := by
    have hc : MDifferentiable C₂ C₁ (@Prod.fst Torus Sphere) := by
      rw [modelWithCornersSelf_prod]
      exact mdifferentiable_fst
    exact Subfibrations.complexJ_mfderiv (hc x)
      ((productConnection.smoothProjection x).mdifferentiableAt (by simp)) v

/-- The metric splitting supplies the complex structure used for the Higgs test. -/
def sourceJ : TotalJ (sourceBundle q h₀ h₁) where
  J := (metricJ q h₀ h₁).J
  square := (metricJ q h₀ h₁).sq
  vertical x v := by
    let p := chartAt (ℂ × ℂ) x x
    let a : ℂ × ℂ := v.val
    have h : a.1 = 0 := (projection_derivative q h₀ h₁ ℝ x a).symm.trans v.property
    change Metric.J q p a = I • a
    apply Prod.ext
    · rfl
    · change Metric.H q (I * a.1) p + I * (a.2 - Metric.H q a.1 p) = I * a.2
      simp [h,Metric.H,Metric.rate,HarmonicMetric.RankOne.coeff]
  base x v :=
    (projection_derivative q h₀ h₁ ℝ x ((metricJ q h₀ h₁).J x v)).trans
      (congrArg (fun z : ℂ => I • z) (projection_derivative q h₀ h₁ ℝ x v).symm)

def sourceTensor : HiggsTensor (sourceBundle q h₀ h₁) where
  theta x :=
    let c : ℂ →ₗ[ℂ] ℂ := (Metric.T_linear q (chartAt (ℂ × ℂ) x x)).mk' _
    ((LinearMap.inr ℝ ℂ ℂ).comp (c.restrictScalars ℝ)).codRestrict
      (verticalSpace ℂ ℂ (sourceBundle q h₀ h₁).f x) (fun v => higgs_vertical q h₀ h₁ x v)
  linear_I x v := by
    apply Subtype.ext
    exact Prod.ext (smul_zero I).symm ((Metric.T_linear q _).map_smul I v)

def targetTensor : HiggsTensor targetBundle where
  theta _ := 0
  linear_I _ _ := (map_zero _).symm

theorem descended_flat :
    (descended q h₀ h₁).IsFlat (sourceHorizontal q h₀ h₁) targetHorizontal :=
  flat_morphism q h₀ h₁

theorem descended_fiberwise :
    (descended q h₀ h₁).FiberwiseHolomorphic := by
  intro x v
  apply Subtype.ext
  exact Subfibrations.complexJ_mfderiv
    ((holomorphic_map q h₀ h₁ x).mdifferentiableAt (by simp))
    ((smooth_real_map q h₀ h₁ x).mdifferentiableAt (by simp)) v.val

/-- Both sides of the Higgs equation live in the target vertical space.
The failure occurs in every fiber. -/
theorem tensor_obstruction (s : Torus) :
    ∃ x : X, projection q h₀ h₁ x = s ∧
      (descended q h₀ h₁).dv x ((sourceTensor q h₀ h₁).theta x 1) ≠
        targetTensor.theta (mapToProduct q h₀ h₁ x) 1 := by
  obtain ⟨x,hx,hn,_⟩ := not_higgs_in_fiber q h₀ h₁ s
  exact ⟨x,hx,fun he => hn (congrArg Subtype.val he)⟩

theorem descended_not_higgs :
    ¬ (descended q h₀ h₁).IsHiggs (sourceJ q h₀ h₁) targetJ
      (sourceTensor q h₀ h₁) targetTensor := by
  intro hh
  obtain ⟨x,_,hx⟩ := tensor_obstruction q h₀ h₁ 0
  exact hx (hh.2 x 1)

private theorem metricJ_on_imaginary (x : X) :
    (show ℂ × ℂ from (sourceJ q h₀ h₁).J x (I,0)) =
      I • (I,(0 : ℂ)) + (higgs q h₀ h₁ x 1 + higgs q h₀ h₁ x 1) := by
  let p := chartAt (ℂ × ℂ) x x
  change Metric.J q p (I,0) =
    I • (I,(0 : ℂ)) + ((0,Metric.T q 1 p) + (0,Metric.T q 1 p))
  apply Prod.ext
  · simp [Metric.J]
  · simp [Metric.J,Metric.vertical,Metric.H,Metric.T,Metric.rate,HarmonicMetric.RankOne.coeff]
    ring

/-- The metric complex structure also detects the obstruction directly:
the Cauchy–Riemann equation fails on the imaginary base axis. -/
theorem complex_obstruction (s : Torus) :
    ∃ x : X, projection q h₀ h₁ x = s ∧
      (descended q h₀ h₁).d x ((sourceJ q h₀ h₁).J x (I,0)) ≠
        targetJ.J (mapToProduct q h₀ h₁ x) ((descended q h₀ h₁).d x (I,0)) := by
  obtain ⟨x,hx,hn,_⟩ := not_higgs_in_fiber q h₀ h₁ s
  refine ⟨x,hx,?_⟩
  let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv R₂ R₂ (mapToProduct q h₀ h₁) x
  let v := (I,(0 : ℂ))
  let t := higgs q h₀ h₁ x 1
  have hL : L (I • v) = I • L v := Subfibrations.complexJ_mfderiv
    ((holomorphic_map q h₀ h₁ x).mdifferentiableAt (by simp))
    ((smooth_real_map q h₀ h₁ x).mdifferentiableAt (by simp)) v
  intro he
  have h : L (I • v + (t + t)) = L (I • v) :=
    (congrArg L (metricJ_on_imaginary q h₀ h₁ x).symm).trans (he.trans hL.symm)
  rw [map_add,map_add,add_eq_left] at h
  have hz : L t = 0 := by
    have ht : (2 : ℝ) • L t = 0 := (two_smul ℝ _).trans h
    exact (smul_eq_zero.mp ht).resolve_left two_ne_zero
  exact hn hz

theorem example_6_13_bundles :
    ¬ CompactSpace X ∧
    (descended q h₀ h₁).FiberwiseHolomorphic ∧
    (descended q h₀ h₁).IsFlat (sourceHorizontal q h₀ h₁) targetHorizontal ∧
    ¬ (descended q h₀ h₁).Pseudoholomorphic (sourceJ q h₀ h₁) targetJ ∧
    ¬ (descended q h₀ h₁).IsHiggs (sourceJ q h₀ h₁) targetJ
      (sourceTensor q h₀ h₁) targetTensor := by
  refine ⟨noncompact q h₀ h₁,descended_fiberwise q h₀ h₁,descended_flat q h₀ h₁,?_,
    descended_not_higgs q h₀ h₁⟩
  intro h
  obtain ⟨x,_,hx⟩ := complex_obstruction q h₀ h₁ 0
  exact hx (h x (I,0))

end NonlinearBKNMorphism.GraphDegree.Noncompact
