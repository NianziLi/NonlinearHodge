import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedMobius
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RulingInvolution

/-!
# Two patches in the elementary modification frame

The domains use the same sheet of the elliptic covering for all
nonzero parameters. In particular the first patch includes the point
at which the second homogeneous component vanishes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

local notation "J" => 𝓘(ℂ,Coord 2)

namespace Frame

variable (M : Frame)

private theorem inverse_germ (a : ℂ) (x : Coord 2) (hx : x ∈ (chart u false a).target) :
    ∃ r : Twisted u → Coord 2, MDifferentiableAt J J r (M.action u x) ∧
      ∀ᶠ y in 𝓝 (M.action u x), r y ∈ (chart u false a).target ∧ M.action u (r y) = y := by
  obtain ⟨r,hr,hd,he⟩ := M.local_inverse u a x hx
  have hs : r (M.action u x) ∈ (chart u false a).target := by rwa [hr]
  exact ⟨r,hd,(hd.continuousAt.eventually ((chart u false a).open_target.eventually_mem hs)).and he⟩

def toPatch (a : ℂ) : Patch 2 (Twisted u) where
  dom := (chart u false a).target
  param := M.action u
  openDom := (chart u false a).open_target
  openImage := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r,_,hr⟩ := M.inverse_germ u a x hx
    filter_upwards [hr] with y hy using ⟨r y,hy.1,hy.2⟩
  meas := by
    have hc : Continuous (complexify (n := 2)) := by
      apply continuous_pi
      intro k
      unfold complexify
      fun_prop
    exact ((M.hol u).continuous.comp hc).measurable
  hol x _ := M.hol u x
  inverse := by
    let D := (chart u false a).target
    have hl := (M.inj_sheet u a).leftInvOn_invFunOn
    refine ⟨Function.invFunOn (M.action u) D,fun x hx => ⟨hl hx,?_⟩⟩
    obtain ⟨r,hd,hr⟩ := M.inverse_germ u a x hx
    apply hd.congr_of_eventuallyEq
    filter_upwards [hr] with y hy
    exact (congrArg (Function.invFunOn (M.action u) D) hy.2.symm).trans (hl hy.1)

end Frame

variable (t : ℝ) (ht : t ≠ 0)

def modifiedP : Patch 2 (Twisted u) :=
  Frame.toPatch u ⟨1,t,1,0,by simpa using ht⟩ 0

def modifiedQ : Patch 2 (Twisted u) :=
  Frame.toPatch u ⟨t,1,0,1,by simpa using ht⟩ 0

theorem source (x : Coord 2) (_hx : x ∈ (modifiedP u t ht).dom) :
    (modifiedP u t ht).param x = raw u (x 0) (x 1 + t) (x 1) := by
  change raw u (x 0) (1*x 1 + t) (1*x 1 + 0) = _
  rw [one_mul,add_zero]

theorem target (x : Coord 2) (_hx : x ∈ (modifiedQ u t ht).dom) :
    (modifiedQ u t ht).param x = raw u (x 0) (1 + t*x 1) 1 := by
  change raw u (x 0) ((t:ℂ)*x 1 + 1) (0*x 1 + 1) = _
  rw [zero_mul,zero_add,add_comm]

theorem hp : point t ∈ (modifiedP u t ht).dom :=
  chart_target u false 0 (-(t:ℂ)/2)

theorem hq : 0 ∈ (modifiedQ u t ht).dom :=
  mem_target u false 0

theorem same_domain :
    (modifiedP u t ht).dom = (patch u false 0).dom ∧
    (modifiedQ u t ht).dom = (patch u false 0).dom := ⟨rfl,rfl⟩

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

