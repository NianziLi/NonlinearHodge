import NonlinearBKNMorphism.Geometry.Graphs.AdaptedComplex
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Linearization.AtlasOfProducts
import NonlinearBKNMorphism.Geometry.Linearization.HiggsAtlas
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The Dolbeault and Higgs coefficients in projection coordinates

In a complex chart realizing the quotient operator, multiplication by
`I` in the fiber coordinates annihilates the antiholomorphic plane
under the normalized complexified reader. For the Higgs tensor we
identify its total coordinate field with the vertical coefficient
used in the linearization, including the base tangent frame.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.BaseCover
open ComplexCoordinates Linearization Linearization.Curved

set_option maxHeartbeats 800000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w}
  {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {D : QuotientDbar P} {θ : AlmostHiggsField P}
  (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


/-- The common chart used for the quotient splitting and the total
complex atlas. -/
def product (i : X) : ProductChart P V :=
  let a := C.adapted hC i
  let _ := realBaseSmooth B S
  { d := a.base
    c := a.total
    base := a.base_holomorphic.of_le (by simp)
    invBase := a.base_inverse.of_le (by simp)
    real := contMDiffOn_chart
    invReal := contMDiffOn_chart_symm
    chart := a.total_smooth
    inv := a.total_inverse
    «over» := C.projects i
    cr := a.fiber_holomorphic }

variable (i : X)

omit [IsScalarTower ℝ ℂ V] in
theorem fiber_read {x : X} (hx : x ∈ (C.atPoint i).e.source) (a : RealT B V x) :
    fiberComponentD B V (C.product hC i).g x a =
      (realD (B × V) (B × V) (C.atPoint i).e x a).2 := by
  let c := C.atPoint i
  let q := ContinuousLinearMap.snd ℝ B V
  have hq : MDifferentiableAt IX 𝓘(ℝ,V) q (c.e x) :=
    mdifferentiableAt_iff_differentiableAt.mpr q.differentiableAt
  have he := realD_comp x hq ((c.forward _ hx).mdifferentiableAt one_ne_zero)
  rw [realD_model,q.hasFDerivAt.fderiv] at he
  exact DFunLike.congr_fun he a

omit [IsScalarTower ℝ ℂ V] in
theorem base_read {x : X} (hx : x ∈ (C.atPoint i).e.source)
    (a : verticalSpace B V P.f x) :
    (realD (B × V) (B × V) (C.atPoint i).e x a.val).1 = 0 := by
  let _ := realBaseSmooth B S
  let c := C.atPoint i
  let q := ContinuousLinearMap.fst ℝ B V
  let b := chartAt B (P.f i)
  have he : q ∘ c.e =ᶠ[𝓝 x] b ∘ P.f := by
    filter_upwards [c.e.open_source.eventually_mem hx] with z hz using (C.projects i z hz).2
  have hq : MDifferentiableAt IX IB q (c.e x) :=
    mdifferentiableAt_iff_differentiableAt.mpr q.differentiableAt
  have hb : MDifferentiableAt IB IB b (P.f x) :=
    (mdifferentiable_chart (I := IB) _).mdifferentiableAt (C.projects i x hx).1
  have hh := realD_congr (D := B × V) (A := B) he
  rw [realD_comp x hq ((c.forward _ hx).mdifferentiableAt one_ne_zero),realD_model,
    q.hasFDerivAt.fderiv,realD_comp x hb (P.smooth.mdifferentiable (by simp) x)] at hh
  refine (DFunLike.congr_fun hh a.val).trans ?_
  exact (congrArg (realD B B b (P.f x)) a.property).trans (map_zero _)

omit [IsScalarTower ℝ ℂ V] in
/-- Every representative of the antiholomorphic plane has zero
holomorphic fiber component. -/
theorem canonical {y : B × V} (hy : y ∈ (C.atPoint i).e.target) (b : B) :
    dbarCoefficient P D (C.product hC i).d.symm (C.product hC i).g
      (C.product hC i).c.symm b y = 0 := by
  let x := (C.atPoint i).e.symm y
  let a := Linearization.baseD (C.product hC i).d.symm y.1 b
  let q := dbarLift P D x ⟨incl01 a,a,rfl⟩
  let v := Classical.choose ((P.T01 x).mkQ_surjective q)
  have hv : vec (vr v) (vi v) ∈ antiPlane P D x := by
    refine ⟨⟨incl01 a,a,rfl⟩,?_⟩
    have he : vec (vr v) (vi v) = v := vec_ext rfl rfl
    rw [he]
    exact (Classical.choose_spec ((P.T01 x).mkQ_surjective q)).symm
  have hx := (C.atPoint i).e.map_target hy
  let L := fiberComponentD B V (C.product hC i).g x
  have hu : L (vi v) = Complex.I • L (vr v) := by
    rw [(mem_antiPlane_iff P D x _ _).mp hv]
    exact (C.fiber_read hC i hx _).trans ((congrArg Prod.snd
      ((C.atPoint i).cr x hx (vr v))).trans
        (congrArg (Complex.I • ·) (C.fiber_read hC i hx _).symm))
  change (2:ℂ)⁻¹ • (L (vr v) + Complex.I • L (vi v)) = 0
  rw [hu,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]

/-- The continuous complex-linear coefficient of the actual Higgs
tensor in the pullback of a constant base coordinate vector. -/
def higgsCoeff (θ : AlmostHiggsField P) (y : B × V) : B →L[ℂ] V := by
  classical
  let c := C.product hC i
  exact if hy : y ∈ c.c.target then
    let hx := c.c.map_target hy
    ((c.frame hx).toLinearMap.comp ((θ.field (c.c.symm y)).comp
      (c.baseFrame (c.over _ hx).1).symm.toLinearMap)).toContinuousLinearMap
    else 0

theorem expression {y : B × V} (hy : y ∈ (C.atPoint i).e.target) (b : B) :
    C.higgsCoeff hC i θ y b =
      readCoord (fiberComponentD B V (C.product hC i).g ((C.atPoint i).e.symm y))
        (θ.field _ (Linearization.baseD (C.product hC i).d.symm y.1 b)).val := by
  let c := C.product hC i
  have hy' : y ∈ c.c.target := hy
  have hx := c.c.map_target hy'
  have e := (c.over _ hx).2
  rw [c.c.right_inv hy'] at e
  have hh : (c.baseFrame (c.over _ hx).1).symm b =
      Linearization.baseD c.d.symm y.1 b := by
    apply (c.baseFrame (c.over _ hx).1).injective
    rw [LinearEquiv.apply_symm_apply,e]
    have h := c.base_right (c.d.map_source (c.over _ hx).1) b
    rw [c.d.left_inv (c.over _ hx).1] at h
    exact h.symm
  unfold higgsCoeff
  dsimp only
  rw [dite_eq_left hy']
  exact congrArg (fun v => c.frame hx (θ.field _ v)) hh

/-- The total field used in the Higgs equations is purely vertical and
its second coordinate is precisely the coefficient above. -/
theorem field_eq {y : B × V} (hy : y ∈ (C.atPoint i).e.target) (b : B) :
    (C.atPoint i).field ((realHiggs P θ).contraction (P.f i) b) y =
      (0,C.higgsCoeff hC i θ y b) := by
  let x := (C.atPoint i).e.symm y
  have hx := (C.atPoint i).e.map_target hy
  have e := (C.projects i _ hx).2
  rw [(C.atPoint i).e.right_inv hy] at e
  let a := (realHiggs P θ).theta x (Linearization.baseD (C.product hC i).d.symm y.1 b)
  have he : (realHiggs P θ).contraction (P.f i) b x = a.val := by
    unfold HiggsTensor.contraction
    rw [← e]
    rfl
  unfold Chart.field
  rw [he,C.expression hC i hy]
  refine Prod.ext (C.base_read i hx a) ?_
  let v := θ.field x (Linearization.baseD (C.product hC i).d.symm y.1 b)
  have eq : v.val = vec a.val ((-P.J x) a).val := by
    obtain ⟨k,hk⟩ := v.property
    have h : a = k := Subtype.ext (by change vr v.val = _; rw [hk]; rfl)
    rw [h]
    exact hk
  exact (C.fiber_read hC i hx a.val).symm.trans
    (((C.product hC i).coordinate_graph hx a).symm.trans
      (congrArg (readCoord (fiberComponentD B V (C.product hC i).g x)) eq.symm))

end NonlinearBKNMorphism.Graphs.BaseCover
