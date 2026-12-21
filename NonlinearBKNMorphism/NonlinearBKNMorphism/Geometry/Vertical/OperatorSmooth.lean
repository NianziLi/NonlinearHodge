import NonlinearBKNMorphism.Geometry.Vertical.OperatorLaws

/-!
# Smoothness of the descended connection

Smoothness of the two quotient splittings is tested on fixed base
vectors. The connection matrix is smooth in the full operator norm,
and the covariant derivative of a moving field has smooth components.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault
open Complex NonlinearHodge.PaperGeometry.MultiComplexRegularity

universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (C : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)


variable [IsManifold 𝓘(ℝ,B) ∞ S]
    [FiniteDimensional ℝ W] (R : B × W → W →L[ℝ] W →L[ℂ] W)

local instance finiteFiber : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
local instance finiteBase : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

/-- Package both entries of the matrix as continuous linear maps. -/
def matrixFamily (y : B × W) : (B × W) →L[ℝ] W →L[ℂ] W := by
  classical
  by_cases hy : y ∈ C.c.target
  · let x := C.c.symm y
    let L (Z : B × W) : W →L[ℂ] W := LinearMap.toContinuousLinearMap (𝕜 := ℂ) {
      toFun := matrix C A D R x Z
      map_add' := fun a b => (matrix_linear C A D R x Z a b 1).1
      map_smul' := fun r a => (matrix_linear C A D R x Z a 0 r).2 }
    exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
      toFun := L
      map_add' := fun Z Z' => ContinuousLinearMap.ext fun a =>
        (matrix_direction C A D R (C.c.map_target hy) Z Z' a 1).1
      map_smul' := fun r Z => ContinuousLinearMap.ext fun a =>
        (matrix_direction C A D R (C.c.map_target hy) Z 0 a r).2 }
  · exact 0

theorem matrixFamily_eq {x : X} (h : x ∈ C.c.source) (Z : B × W) (a : W) :
    matrixFamily C A D R (C.c x) Z a = matrix C A D R x Z a := by
  classical
  unfold matrixFamily
  rw [dite_eq_left (C.c.map_source h)]
  exact congrArg (fun x => matrix C A D R x Z a) (C.c.left_inv h)

theorem matrixFamily_smooth {y : B × W} (h : y ∈ C.c.target)
    (hr : ContDiffAt ℝ ∞ R y) : ContDiffAt ℝ ∞ (matrixFamily C A D R) y := by
  refine contDiffAt_clm_of_apply _ _ fun Z => contDiffAt_clm_of_apply _ _ fun a => ?_
  let F := horizontal C A D Z.1
  have hf : ContDiffAt ℝ ∞ F y := by
    have e := horizontal_smooth C A D (C.c.map_target h) Z.1
    rwa [C.c.right_inv h] at e
  have df := hf.fderiv_right (m := ∞) (by simp)
  have hp : ContDiffAt ℝ ∞ (fun t => verticalPrime F t a) y := by
    let L := ((2 : ℂ)⁻¹ • (ContinuousLinearMap.fst ℂ W W -
      I • ContinuousLinearMap.snd ℂ W W)).restrictScalars ℝ
    exact L.contDiff.contDiffAt.comp y
      ((df.clm_apply (contDiffAt_const (c := ((0:B),a)))).prodMk
        (df.clm_apply (contDiffAt_const (c := ((0:B),I • a)))))
  let T := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ
  have hR : ContDiffAt ℝ ∞ (fun t => R t (Z.2 - F t) a) y :=
    (T.contDiff.contDiffAt.comp y (hr.clm_apply
      ((contDiffAt_const (c := Z.2)).sub hf))).clm_apply (contDiffAt_const (c := a))
  apply (hp.neg.add hR).congr_of_eventuallyEq
  filter_upwards [C.c.open_target.eventually_mem h] with z hz
  have he := matrixFamily_eq C A D R (C.c.map_target hz) Z a
  unfold matrix coefficient at he
  rw [C.c.right_inv hz] at he
  exact he

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem mder_smooth {v : M → E} {k : M → W}
    (hk : ContMDiffAt IE 𝓘(ℝ,W) ∞ k s)
    (hv : ContMDiffAt IE IE ∞ (fun y => mder (chartAt E s) y (v y)) s) :
    ContMDiffAt IE 𝓘(ℝ,W) ∞ (fun y => mder k y (v y)) s := by
  let c := chartAt E s
  have hs : s ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt IE IE ∞ c s := contMDiffAt_extChartAt
  have hi : ContMDiffAt IE IE ∞ c.symm (c s) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))
  let u := k ∘ c.symm
  have df : ContDiffAt ℝ ∞ u (c s) :=
    contMDiffAt_iff_contDiffAt.mp (hk.comp_of_eq hi (c.left_inv hs))
  have dd : ContMDiffAt IE 𝓘(ℝ,E →L[ℝ] W) ∞ (fderiv ℝ u) (c s) :=
    contMDiffAt_iff_contDiffAt.mpr (df.fderiv_right (m := ∞) (by simp))
  have eg : k =ᶠ[𝓝 s] u ∘ c := by
    filter_upwards [c.open_source.mem_nhds hs] with y hy
    exact (congrArg k (c.left_inv hy)).symm
  apply ((dd.comp s hc).clm_apply hv).congr_of_eventuallyEq
  have de := (df.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [c.open_source.mem_nhds hs, eg.eventuallyEq_nhds, hc.continuousAt.eventually de]
    with y hy eq dy
  have dc : ContMDiffAt IE IE ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have dg := eq.mfderiv_eq (I := IE) (I' := 𝓘(ℝ,W))
  rw [mfderiv_comp y (dy.differentiableAt one_ne_zero).mdifferentiableAt
    (dc.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at dg
  exact DFunLike.congr_fun dg (v y)

namespace FiberConnection
variable (L : FiberConnection P W)

/-- Smooth inputs give smooth components of the derivative, in each
frame of the original family. -/
theorem covariant_smooth (hL : L.Smooth)
    (i : X) (h : f s ∈ (L.chart i).c.source)
    (hf : ∀ᶠ t in 𝓝 s, ContMDiffAt IE IX ∞ f t)
    (hσ : ∀ᶠ t in 𝓝 s, ContMDiffAt IE 𝓘(ℝ,W) ∞ (components (L.chart i) f σ) t)
    {v : M → E} (hv : ContMDiffAt IE IE ∞ (fun y => mder (chartAt E s) y (v y)) s) :
    ContMDiffAt IE 𝓘(ℝ,W) ∞
      (components (L.chart i) f (fun t => L.covariant A D f σ t (v t))) s := by
  have hd₁ := hf
  have hd₂ := hσ
  have hf := hf.self_of_nhds
  have hσ := hσ.self_of_nhds
  let c := L.chart i
  let a := components c f σ
  have ht := c.c.map_source h
  have he := (c.chartAt h).comp s hf
  have hR := matrixFamily_smooth c A D (L.symbol i) ht
    ((hL i).contDiffAt (c.c.open_target.mem_nhds ht))
  have hm := (contMDiffAt_iff_contDiffAt.mpr hR).comp s he
  have hd := mder_smooth hσ hv
  have dk := mder_smooth he hv
  let T := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ
  have ht' : ContMDiff 𝓘(ℝ,W →L[ℂ] W) 𝓘(ℝ,W →L[ℝ] W) ∞ T :=
    contMDiff_iff_contDiff.mpr T.contDiff
  apply (hd.add (((ht' _).comp s (hm.clm_apply dk)).clm_apply hσ)).congr_of_eventuallyEq
  filter_upwards [hd₁,hd₂,hf.continuousAt.eventually (c.c.open_source.mem_nhds h)]
    with t ht₁ ht₂ ht'
  have ee := L.covariant_frame A D f σ i ht' (ht₁.mdifferentiableAt (by simp))
    (ht₂.mdifferentiableAt (by simp)) (v t)
  exact ee.trans (congrArg (mder a t (v t) + ·)
    (matrixFamily_eq c A D (L.symbol i) ht' (direction c f t (v t)) (a t)).symm)

end FiberConnection
end NonlinearBKNMorphism.Vertical.Native
