import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveManifold
import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalIntegrability

/-!
# The complex structure on the projective fibres

In the preferred affine chart projection has first derivative the first
projection. Restricting an arbitrary coordinate change to the vertical
slice leaves an ordinary projective transformation of complex vector
spaces. Its holomorphicity gives the complex structure in every chart.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective

variable {B : Type} {S E ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {s t : S} {i j : ι} {m : ℕ} (D : ProjectiveData B S E ι m)

local notation "W₀" => Model m
local notation "X₀" => B × Model m
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E


open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open Graphs.ComplexCoordinates
open Subfibrations

private theorem chart_identity {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold 𝓘(ℝ,G) ∞ Y]
    (x : Y) (v : G) : realD G G (chartAt G x) x v = v := by
  unfold realD
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source G x)]
  exact tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ,G)) x)

theorem base_deriv (x : D.Space) (v : X₀) : realD X₀ B D.proj x v = v.1 := by
  let c := chartAt B (D.proj x)
  let a := chartAt X₀ x
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (D.proj x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have ha : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ a x :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds (mem_chart_source _ _))
  let l := ContinuousLinearMap.fst ℝ B W₀
  have he : realD X₀ B (c ∘ D.proj) x = realD X₀ B (l ∘ a) x := rfl
  rw [realD_comp x (hc.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)) ((D.smooth_proj x).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)),
    realD_comp x l.differentiableAt.mdifferentiableAt (ha.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)),
    realD_model,l.fderiv] at he
  have h := DFunLike.congr_fun he v
  change realD B B (chartAt B (D.proj x)) (D.proj x) _ = l (realD X₀ X₀ (chartAt X₀ x) x v) at h
  rw [chart_identity,chart_identity] at h
  exact h

def sectionAt (x : D.Space) (z : W₀) : D.Space :=
  let a := chartAt X₀ x
  a.symm ((a x).1,z)

def center (x : D.Space) : W₀ := (chartAt X₀ x x).2

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem section_center (x : D.Space) : D.sectionAt x (D.center x) = x :=
  (chartAt X₀ x).left_inv (mem_chart_source _ _)

private theorem slice (x : D.Space) :
    MDifferentiableAt 𝓘(ℝ,W₀) 𝓘(ℝ,X₀) (D.sectionAt x) (D.center x) ∧
      ∀ v, realD W₀ X₀ (D.sectionAt x) (D.center x) v = (0,v) := by
  let a := chartAt X₀ x
  let k := fun z : W₀ => ((a x).1,z)
  have hx := mem_chart_source X₀ x
  have hf : MDifferentiableAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) a x :=
    (contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hx)).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hg : MDifferentiableAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) a.symm (a x) :=
    (contMDiffOn_chart_symm.contMDiffAt
      (a.open_target.mem_nhds (a.map_source hx))).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hk := (hasFDerivAt_const (𝕜 := ℝ) (a x).1 (D.center x)).prodMk (hasFDerivAt_id (D.center x))
  have hd : MDifferentiableAt 𝓘(ℝ,W₀) 𝓘(ℝ,X₀) k (D.center x) :=
    mdifferentiableAt_iff_differentiableAt.mpr hk.differentiableAt
  have hg' : MDifferentiableAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) a.symm (k (D.center x)) := hg
  refine ⟨hg'.comp _ hd,fun v => ?_⟩
  have hi := realD_left_inv a hx hf hg ((0 : B),v)
  rw [show realD X₀ X₀ a x (0,v) = (0,v) from chart_identity _ _] at hi
  change realD W₀ X₀ (a.symm ∘ k) (D.center x) v = _
  rw [realD_comp _ hg' hd,realD_model]
  have h : fderiv ℝ k (D.center x) v = (0,v) := DFunLike.congr_fun hk.fderiv v
  rw [ContinuousLinearMap.comp_apply,h]
  exact hi

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem center_ray (x : D.Space) :
    point (D.preferred x) (D.center x) = D.ray x := by
  let e := D.preferred x
  change (affineChart e).symm (affineChart e (D.product (D.frames.indexAt (D.proj x)) x).2) = _
  rw [D.prod_center]
  exact (affineChart e).left_inv (D.preferred_mem x)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
private theorem coord_hol {x : D.Space} (hi : D.proj x ∈ D.frames.baseSet i) (d : Fr)
    (hd : (D.product i x).2 ∈ (affineChart d).source) :
    DifferentiableAt ℂ (D.coordinate i d ∘ D.sectionAt x) (D.center x) := by
  let s := D.proj x
  let j := D.frames.indexAt s
  let e := D.preferred x
  let L := D.frames.coordChange j i s
  have hj : s ∈ D.frames.baseSet j := D.frames.mem_baseSet_at s
  have he (z : W₀) : D.sectionAt x z = (D.product j).symm (s,point e z) := by
    change (D.product j).symm ((chartAt B s).symm ((chartAt B s) s),point e z) = _
    rw [(chartAt B s).left_inv (mem_chart_source _ _)]
  have h : D.coordinate i d ∘ D.sectionAt x = ratioCoord d ∘ L ∘ AffineLines.realize e := by
    funext z
    change affineChart d (D.product i (D.sectionAt x z)).2 = _
    rw [he,D.change (q := (s,point e z)) hj hi]
    exact D.transform_ratio hj hi e d z
  obtain ⟨hn,ht⟩ := D.transformed hj hi e (D.center x)
  have hm : D.unitary.lineChange j i s (point e (D.center x)) ∈ (affineChart d).source := by
    rw [show point e (D.center x) = D.ray x from D.center_ray x]
    exact hd
  have hw := (chart_source d _ hn).mp (ht ▸ hm)
  rw [h]
  exact ((ratio_smooth d _ hw).differentiableAt (by simp)).comp (D.center x)
    (L.differentiableAt.comp (D.center x) ((AffineLines.realize_smooth e).contDiffAt.differentiableAt (by simp)))

private theorem vertical_fst (x : D.Space) (v : verticalSpace B W₀ D.proj x) :
    (show X₀ from v.val).1 = 0 := (D.base_deriv x v.val).symm.trans v.property

def verticalJ : VerticalEnd B W₀ D.proj := fun x =>
  { toFun := fun v => ⟨((0 : B),Complex.I • (show X₀ from v.val).2), D.base_deriv x _⟩
    map_add' := by
      intro v w
      apply Subtype.ext
      exact Prod.ext (zero_add (0 : B)).symm (smul_add _ (show X₀ from v.val).2
        (show X₀ from w.val).2)
    map_smul' := by
      intro a v
      apply Subtype.ext
      exact Prod.ext (show a • (0 : B) = 0 from smul_zero a).symm (smul_comm Complex.I a (show X₀ from v.val).2) }

theorem square (x : D.Space) (v : verticalSpace B W₀ D.proj x) :
    D.verticalJ x (D.verticalJ x v) = -v := by
  apply Subtype.ext
  let a : X₀ := v.val
  change ((0 : B),Complex.I • Complex.I • a.2) = (-a.1,-a.2)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,show a.1 = 0 from D.vertical_fst x v,neg_zero]

theorem coord_vertical {x : D.Space} (hi : D.proj x ∈ D.frames.baseSet i) (d : Fr)
    (hd : (D.product i x).2 ∈ (affineChart d).source) (v : verticalSpace B W₀ D.proj x) :
    realD X₀ W₀ (D.coordinate i d) x (D.verticalJ x v).val =
      Complex.I • realD X₀ W₀ (D.coordinate i d) x v.val := by
  let q := D.coordinate i d
  let a : X₀ := v.val
  have h : MDifferentiableAt 𝓘(ℝ,X₀) 𝓘(ℝ,W₀) q (D.sectionAt x (D.center x)) := by
    rw [D.section_center]
    exact (D.smooth_coord _ _ hi hd).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hm := D.coord_hol hi d hd
  have he (w : W₀) : realD X₀ W₀ q x (0,w) =
      fderiv ℂ (q ∘ D.sectionAt x) (D.center x) w := by
    have h' := realD_comp (D.center x) h (D.slice x).1
    rw [realD_model,D.section_center] at h'
    have hg := (hm.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hg] at h'
    have hb := DFunLike.congr_fun h' w
    rw [ContinuousLinearMap.comp_apply,(D.slice x).2] at hb
    exact hb.symm
  have ha : a = (0,a.2) := Prod.ext (D.vertical_fst x v) rfl
  change realD X₀ W₀ q x (0,Complex.I • a.2) = Complex.I • realD X₀ W₀ q x a
  conv_rhs => rw [ha]
  rw [he,he,map_smul]

theorem coord_preferred (x : D.Space) (v : X₀) :
    realD X₀ W₀ (D.coordinate (D.frames.indexAt (D.proj x)) (D.preferred x)) x v = v.2 := by
  let a := chartAt X₀ x
  let l := ContinuousLinearMap.snd ℝ B W₀
  have ha : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ a x :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds (mem_chart_source _ _))
  change realD X₀ W₀ (l ∘ a) x v = _
  rw [realD_comp x l.differentiableAt.mdifferentiableAt (ha.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)),
    realD_model,l.fderiv,ContinuousLinearMap.comp_apply,
    show realD X₀ X₀ a x v = v from chart_identity x v]
  rfl


theorem probes : Vertical.Probes D.verticalJ := by
  intro x
  let i := D.frames.indexAt (D.proj x)
  let e := D.preferred x
  refine ⟨D.coordinate i e,?_,?_⟩
  · intro v w hvw
    refine Subtype.ext (Prod.ext ((D.vertical_fst x v).trans (D.vertical_fst x w).symm) ?_)
    exact ((D.coord_preferred x v.val).symm.trans hvw).trans (D.coord_preferred x w.val)
  · let a := chartAt X₀ x
    filter_upwards [a.open_source.eventually_mem (mem_chart_source X₀ x)] with y hy
    have h : D.proj y ∈ D.frames.baseSet i := hy.1
    have ht : (D.product i y).2 ∈ (affineChart e).source := hy.2.2
    exact ⟨D.smooth_coord i e h ht,D.coord_vertical h e ht⟩

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
