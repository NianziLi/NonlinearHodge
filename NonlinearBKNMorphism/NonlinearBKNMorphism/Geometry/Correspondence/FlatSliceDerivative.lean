import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalFlatGauge

/-!
# Simultaneous motion on a flat sheet

When the base and the fiber variable move along a single parametrized section
of the path quotient, its differential splits into the flat horizontal lift and
the vertical differential of the moving fiber point.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]

local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

open Filter Global Hamiltonian GeometricData Sections
open NzLean.DifferentialGeometry.Lemma232

namespace Axes

set_option maxHeartbeats 1200000

theorem slice_derivative (x : X) {t : B} (ht : (t,(0 : V)) ∈ domain L x) {f : B → Y}
    (hf : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,V) f t) (a : B) :
    let p := slicePath L x t
    let q := (atlas K).point L p (f t)
    D B A (fun s => (atlas K).point L (slicePath L x s) (f s)) t a =
      (show A from lifts (P := bundleP) (realConnection L) ((bundleP).f x) a q) +
      (show A from ((dev).vf p (f t) (D B V f t a)).val) := by
  intro p q
  let i := f t
  let e := fiberChart L i
  let u := param L x i
  let d := e ∘ f
  have hi : f t ∈ e.source := ⟨mem_chart_source _ _,Set.mem_univ _⟩
  have hd : DifferentiableAt ℝ d t := mdifferentiableAt_iff_differentiableAt.mp
    ((((fiberChart_smooth L i).contMDiffAt
      (e.open_source.mem_nhds hi)).mdifferentiableAt (by simp)).comp t hf)
  have h₀ : d t = 0 := by
    change (radius L i)⁻¹ • (chartAt V i i - chartAt V i i) = (0 : V)
    rw [sub_self,smul_zero]
  have he : ∀ᶠ s in 𝓝 t, e.symm (d s) = f s :=
    (hf.continuousAt.eventually (e.open_source.eventually_mem hi)).mono fun _ h => e.left_inv h
  have hu : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) u (t,d t) := by
    rw [h₀]
    exact ((family L x).forward ht i).mdifferentiableAt (by simp)
  have hq : q = u (t,0) := by
    have h := he.self_of_nhds
    rw [h₀] at h
    exact congrArg ((atlas K).point L p) h.symm
  have hhor : D A A u (t,0) (a,0) =
      (show A from lifts (P := bundleP) (realConnection L) ((bundleP).f x) a q) := by
    rw [hq,← flat_push L x i _ ht a]
    exact (family L x).dp_dq ht i _
  let g := (atlas K).point L p
  have hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ g := real_smooth ((atlas K).point_hol L p)
  let j : B → A := fun s => (t,d s)
  let k : B → A := fun s => (s,d s)
  have hj := (hasFDerivAt_const t t (𝕜 := ℝ)).prodMk hd.hasFDerivAt
  have hk := (hasFDerivAt_id t (𝕜 := ℝ)).prodMk hd.hasFDerivAt
  have eqj : g ∘ f =ᶠ[𝓝 t] u ∘ j := he.mono fun s hs => congrArg g hs.symm
  have eqk : (fun s => (atlas K).point L (slicePath L x s) (f s)) =ᶠ[𝓝 t] u ∘ k :=
    he.mono fun s hs => congrArg ((atlas K).point L (slicePath L x s)) hs.symm
  have ev := eqj.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,A))
  have ef := eqk.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,A))
  rw [mfderiv_comp t ((hg _).mdifferentiableAt (by simp)) hf,
    mfderiv_comp t (f := j) hu hj.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,show fderiv ℝ j t = _ from hj.fderiv] at ev
  rw [mfderiv_comp t (f := k) hu hk.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,show fderiv ℝ k t = _ from hk.fderiv] at ef
  let v := fderiv ℝ d t a
  have hv : (show A from ((dev).vf p (f t) (D B V f t a)).val) = D A A u (t,d t) (0,v) :=
    DFunLike.congr_fun ev a
  refine (DFunLike.congr_fun ef a).trans ?_
  change D A A u (t,d t) (a,v) = _
  rw [hv,h₀,← hhor,← map_add]
  simp

end Axes
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
