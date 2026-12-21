import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernHorizontal
import NonlinearBKNMorphism.Geometry.Correspondence.FieldGeometry

/-!
# Comparing base and vertical brackets in an adapted holomorphic chart

Naturality of the Lie bracket lets us read the curvature equation
on the original manifold as an identity of vertical vector fields
in projection coordinates.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D) (i : X) {x : X}

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open VectorField Coupling Coupling.Global Graphs.Hamiltonian

local instance chartBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance chartDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance chartComplete : CompleteSpace (B × E) := FiniteDimensional.completeSpace ℝ (B × E)

include hC in
theorem direction_eq (v : B) : direction (P := P) i v = axisCoord (P.f i) v := by
  let c := C.product hC i
  have hs := (c.over i (C.mem i)).1
  have e : Coupling.Global.D B B c.d (P.f i)
      (Linearization.baseD c.d.symm (c.d (P.f i)) (mfderiv IC IC c.d (P.f i) v)) =
      direction (P := P) i v :=
    chart_inverse c.d _ hs c.real c.invReal _
  rw [c.base_left hs] at e
  exact e.symm

variable (c : ProductChart P E) (hx : x ∈ c.c.source)

include hx in
private theorem bracket_read {Y Z : (t : X) → TangentSpace IR t}
    {U V : B × E → B × E}
    (hU : ContDiffAt ℝ ∞ U (c.c x)) (hV : ContDiffAt ℝ ∞ V (c.c x))
    (hY : ∀ t ∈ c.c.source, U (c.c t) = realD (B × E) (B × E) c.c t (Y t))
    (hZ : ∀ t ∈ c.c.source, V (c.c t) = realD (B × E) (B × E) c.c t (Z t)) :
    lieBracket ℝ U V (c.c x) =
      realD (B × E) (B × E) c.c x (mlieBracket IR Y Z x) := by
  have inv (t : X) (ht : t ∈ c.c.source) :
      (realD (B × E) (B × E) c.c t).inverse = realD (B × E) (B × E) c.c.symm (c.c t) := by
    have hf := (c.chartAt ht).mdifferentiableAt (by simp)
    have hg := (c.invAt (c.c.map_source ht)).mdifferentiableAt (by simp)
    have he := realD_left_inv c.c.symm (c.c.map_source ht) hg
      (by rw [c.c.left_inv ht]; exact hf)
    rw [c.c.left_inv ht] at he
    exact ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext he)
      (ContinuousLinearMap.ext (realD_left_inv c.c ht hf hg))
  have pull {W : B × E → B × E} {F : (t : X) → TangentSpace IR t}
      (h : ∀ t ∈ c.c.source, W (c.c t) = realD (B × E) (B × E) c.c t (F t)) :
      mpullback IR IR c.c W =ᶠ[𝓝 x] F := by
    filter_upwards [c.c.open_source.eventually_mem hx] with t ht
    change (realD (B × E) (B × E) c.c t).inverse (W (c.c t)) = F t
    rw [inv t ht,h t ht]
    exact realD_left_inv c.c ht ((c.chartAt ht).mdifferentiableAt (by simp))
      ((c.invAt (c.c.map_source ht)).mdifferentiableAt (by simp)) _
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold IR (minSmoothness ℝ 2) X := by rw [hmin]; infer_instance
  have hf := c.chartAt hx
  have hg := c.invAt (c.c.map_source hx)
  have axis {W : B × E → B × E} (hw : ContDiffAt ℝ ∞ W (c.c x)) :
      MDifferentiableAt IR (ModelWithCorners.prod IR IR)
        (fun z => (⟨z,W z⟩ : TangentBundle IR (B × E))) (c.c x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
    simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_iff_contDiffAt.mpr hw)
  have h := mpullback_mlieBracket (I := IR) (I' := IR) (f := ⇑c.c) (x₀ := x)
    (V := U) (W := V) (axis hU) (axis hV) hf (by rw [hmin]; simp)
  have e := h.trans ((pull hY).mlieBracket_vectorField_eq (pull hZ))
  change (realD (B × E) (B × E) c.c x).inverse (mlieBracket IR U V (c.c x)) = _ at e
  rw [inv _ hx] at e
  have hi := realD_left_inv c.c.symm (c.c.map_source hx) (hg.mdifferentiableAt (by simp))
    (by rw [c.c.left_inv hx]; exact hf.mdifferentiableAt (by simp))
  rw [c.c.left_inv hx] at hi
  have ee := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := B × E)
    (V := U) (W := V) (s := Set.univ)
  rw [lieBracketWithin_univ] at ee
  rw [← e]
  exact (congrFun ee _).symm.trans (hi _).symm

include hx in
theorem read_component {Y Z : (t : X) → TangentSpace IR t}
    {U V : B × E → E} (a b : B)
    (hU : ContDiffAt ℝ ∞ U (c.c x)) (hV : ContDiffAt ℝ ∞ V (c.c x))
    (hY : ∀ t ∈ c.c.source, (a,U (c.c t)) = realD (B × E) (B × E) c.c t (Y t))
    (hZ : ∀ t ∈ c.c.source, (b,V (c.c t)) = realD (B × E) (B × E) c.c t (Z t)) :
    along a U V (c.c x) - along b V U (c.c x) =
      (realD (B × E) (B × E) c.c x (mlieBracket IR Y Z x)).2 := by
  let p := c.c x
  let A := fun q => (a,U q)
  let B' := fun q => (b,V q)
  have ha : ContDiffAt ℝ ∞ A p := contDiffAt_const.prodMk hU
  have hb : ContDiffAt ℝ ∞ B' p := contDiffAt_const.prodMk hV
  have hu := bracket_read c hx ha hb hY hZ
  rw [← hu,lieBracket,Prod.snd_sub]
  have dA := (hasFDerivAt_snd.comp p (ha.differentiableAt (by simp)).hasFDerivAt).fderiv
  have dB := (hasFDerivAt_snd.comp p (hb.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact congrArg₂ (· - ·) (DFunLike.congr_fun dB (A p)) (DFunLike.congr_fun dA (B' p))

variable (A : AlmostConnection P) (H : RealConnection B E P.f)
  (ha : InducesPartial P H A) (hd : InducesDbar P H D) (hA : RelativeLift A)

include ha hd hA in
theorem read_curvature (hi : x ∈ (C.atPoint i).e.source) (a b : B) :
    curvature (horizontal C hC i A) a b ((C.atPoint i).e x) =
      (realD (B × E) (B × E) (C.atPoint i).e x (curvatureAxis H (P.f i) a b x)).2 := by
  let c := C.product hC i
  have lift (v : B) (t : X) (ht : t ∈ c.c.source) :
      (v,horizontal C hC i A v (c.c t)) =
        realD (B × E) (B × E) c.c t (horizontalAxis H (P.f i) v t) := by
    have e := horizontal_push C hC i A H ha hd (c.c.map_source ht) v
    change (v,horizontal C hC i A v (c.c t)) = realD (B × E) (B × E) c.c (c.c.symm (c.c t))
      (H.lift (c.c.symm (c.c t)) (Linearization.baseD c.d.symm (c.c t).1 v)) at e
    rw [c.c.left_inv ht,(c.over _ ht).2] at e
    exact e
  have d (v : B) := (horizontal_regular C hC i A hA (c.c.map_source hi) v).1
  rw [curvature_along]
  exact read_component c hi a b (d a) (d b) (lift a) (lift b)

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
