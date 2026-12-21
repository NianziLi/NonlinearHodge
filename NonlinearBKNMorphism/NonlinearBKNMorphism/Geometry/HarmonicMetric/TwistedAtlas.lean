import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedTransitions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Holomorphic patches of the unitary ruling

Each split parametrization is holomorphic on the entire universal
cover of the base times the affine fiber chart. The patch domain only
restricts the base coordinate to make the parametrization injective.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

local notation "J" => 𝓘(ℂ,Coord 2)

theorem maximal (i : Bool) (a : ℂ) :
    chart u i a ∈ IsManifold.maximalAtlas J ∞ (Twisted u) :=
  IsManifold.subset_maximalAtlas ⟨(i,a),rfl⟩

theorem mem_target (i : Bool) (x : Coord 2) :
    x ∈ (chart u i (x 0)).target :=
  (Square.covering.isLocalHomeomorph Square.π Square.lattice).self_mem_localInverseAt_target

theorem param_smooth (i : Bool) : ContMDiff J J ∞ (param u i) :=
  fun x => contMDiffAt_symm_of_mem_maximalAtlas (maximal u i (x 0)) (mem_target u i x)

theorem chart_smooth (i : Bool) (a : ℂ) {y : Twisted u} (h : y ∈ (chart u i a).source) :
    ContMDiffAt J J ∞ (chart u i a) y :=
  contMDiffAt_of_mem_maximalAtlas (maximal u i a) h

def patch (i : Bool) (a : ℂ) : Patch 2 (Twisted u) where
  dom := (chart u i a).target
  param := param u i
  openDom := (chart u i a).open_target
  openImage := by
    have he : param u i '' (chart u i a).target = (chart u i a).source := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (chart u i a).map_target hx
      · exact fun h => ⟨_,(chart u i a).map_source h,(chart u i a).left_inv h⟩
    rw [he]
    exact (chart u i a).open_source
  meas := by
    have hc : Continuous (complexify (n := 2)) := by
      apply continuous_pi
      intro k
      unfold complexify
      fun_prop
    exact ((param_continuous u i).comp hc).measurable
  hol x _ := (param_smooth u i x).mdifferentiableAt (by simp)
  inverse := ⟨chart u i a,fun _ hx => ⟨(chart u i a).right_inv hx,
    (chart_smooth u i a ((chart u i a).map_target hx)).mdifferentiableAt (by simp)⟩⟩

theorem patch_param (i : Bool) (z : ℂ) (x : Coord 2) :
    (patch u i z).param x =
      if i then raw u (x 0) 1 (x 1) else raw u (x 0) (x 1) 1 :=
  param_raw u i x

theorem patch_mem (i : Bool) (z w : ℂ) : ![z,w] ∈ (patch u i z).dom :=
  chart_target u i z w

theorem patch_surjective (y : Twisted u) :
    ∃ i a x, x ∈ (patch u i a).dom ∧ (patch u i a).param x = y := by
  obtain ⟨⟨i,a⟩,h⟩ := chart_cover u y
  exact ⟨i,a,_,(chart u i a).map_source h,(chart u i a).left_inv h⟩

theorem patch_overlap (i j : Bool) (a b : ℂ) (x y : Coord 2)
    (_hx : x ∈ (patch u i a).dom) (hy : y ∈ (patch u j b).dom)
    (h : (patch u i a).param x = (patch u j b).param y) :
    ∃ d k : ℂ, ‖k‖ = 1 ∧ (i ≠ j → x 1 ≠ 0) ∧
      let g : Coord 2 → Coord 2 := fun t => ![t 0+d,k * (if i=j then t 1 else (t 1)⁻¹)]
      g x = y ∧ ∀ᶠ t in 𝓝 x, (patch u i a).param t = (patch u j b).param (g t) := by
  change param u i x = param u j y at h
  have hs : param u i x ∈ (chart u j b).source := by
    rw [h]
    exact (chart u j b).map_target hy
  obtain ⟨d,_,hn,he⟩ := change_param u i j b x hs
  refine ⟨d,(weight u j d)⁻¹,by rw [norm_inv,weight_norm,inv_one],hn,?_,?_⟩
  · exact he.self_of_nhds.symm.trans ((congrArg (chart u j b) h).trans
      ((chart u j b).right_inv hy))
  filter_upwards [he,(param_continuous u i).continuousAt.eventually
    ((chart u j b).open_source.eventually_mem hs)] with t ht h₁
  change param u i t = param u j (transition u i j d t)
  rw [← ht]
  exact ((chart u j b).left_inv h₁).symm

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

