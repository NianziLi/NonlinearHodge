import NonlinearBKNMorphism.Geometry.Vertical.OperatorLaws
import NonlinearBKNMorphism.Geometry.Vertical.AmbientDbar
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalCharts
import NonlinearBKNMorphism.Geometry.Linearization.FiberConnection

/-!
# Comparing the two vertical derivative constructions

The torsion identity used for Proposition 2.22 supplies the vertical
symbol change law. For such a fiber derivative, the general construction
of 2.14 recovers the given intrinsic operators on actual vertical fields.
No torsion condition enters the general construction or the metric one.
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

namespace NonlinearBKNMorphism.Vertical.Native


set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IX" => 𝓘(ℝ,B × E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)



open NzLean.ComplexGeometry.AssociatedBundle
local instance realComp : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance fiberComp : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E

variable (C C' : ProductChart P E) (N : FiberDerivative P)
    (A : AlmostConnection P) (D : QuotientDbar P) {x : X}

theorem symbol_compatible (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) :
    Native.FiberChange (C.transition C')
      (fun y => (N.symbol C y).restrictScalars ℝ)
      (fun y => (N.symbol C' y).restrictScalars ℝ) (C.c x) (C'.c x) := by
  intro w a
  change _ + N.symbol C' (C'.c x) (verticalD (C.transition C') (C.c x) w)
    (verticalD (C.transition C') (C.c x) a) =
      verticalD (C.transition C') (C.c x) (N.symbol C (C.c x) w a)
  rw [N.symbol_eq C h,N.symbol_eq C' h']
  exact N.transform C C' h h' w a

/-- The special case used in Proposition 2.22. -/
def ofFiberDerivative : Native.FiberConnection P E where
  chart x := (product_at P x).choose
  mem x := (product_at P x).choose_spec
  symbol i y := (N.symbol (product_at P i).choose y).restrictScalars ℝ
  compatible _ _ _ h h' := symbol_compatible _ _ N h h'

theorem ofFiberDerivative_dolbeault : (ofFiberDerivative N).FiberDolbeault := by
  intro i x _ a
  let R := N.symbol (product_at P i).choose ((product_at P i).choose.c x)
  exact map_smul R Complex.I a

variable (U : ∀ x, P.T10 x)

theorem component_deriv (hx : x ∈ C.c.source)
    (hU : SmoothComplexAt B E (fun y => (U y).val) x) :
    MDifferentiableAt IX 𝓘(ℝ,E) (components C id U) x ∧ ∀ v : B × E,
      mder (components C id U) x v =
        fderiv ℝ (C.components U) (C.c x) (direction (E := B × E) C id x v) := by
  have he : components C id U =ᶠ[𝓝 x] C.components U ∘ C.c := by
    filter_upwards [C.c.open_source.eventually_mem hx] with y hy
    exact (C.components_frame U hy).symm
  have dc := (C.chartAt hx).mdifferentiableAt (by simp)
  have du := ((C.components_smooth U hx hU).differentiableAt (by simp)).mdifferentiableAt
  refine ⟨(du.comp x dc).congr_of_eventuallyEq he,fun v => ?_⟩
  have e := he.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp x du dc,mfderiv_eq_fderiv] at e
  exact DFunLike.congr_fun e v

theorem vertical_matrix (hx : x ∈ C.c.source)
    (R : B × E → E →L[ℝ] E →L[ℂ] E) (a b : E) :
    matrix C A D R x (0,a) b = R (C.c x) a b := by
  have he : horizontal C A D 0 =ᶠ[𝓝 (C.c x)] fun _ => 0 := by
    filter_upwards [C.c.open_target.eventually_mem (C.c.map_source hx)] with z hz
    have h := (horizontal_linear C A D hz 0 0 0).2
    simpa using h
  change -verticalPrime (horizontal C A D 0) (C.c x) b +
    R (C.c x) (a - horizontal C A D 0 (C.c x)) b = _
  unfold verticalPrime
  rw [he.fderiv_eq,he.eq_of_nhds,fderiv_fun_const]
  simp [splitC,coeff10]

/-- On each real vertical axis the derivative is the sum of the
original (1,0) and (0,1) fiber operators of Proposition 2.22. -/
theorem recover_fiber (K : Curved.FiberConnection P) (hx : x ∈ C.c.source)
    (hU : SmoothComplexAt B E (fun y => (U y).val) x) (a : E) :
    (ofFiberDerivative K.toFiberDerivative).covariant (E := B × E) A D id U x
        (vr (C.constant a x).val) =
      K.cov x U (C.constant a x) + K.covBar x U (C.antiConstant a x) := by
  let L := ofFiberDerivative K.toFiberDerivative
  let R := fun y => (K.symbol C y).restrictScalars ℝ
  let z : B × E := vr (C.constant a x).val
  have da := component_deriv C U hx hU
  let c := L.chart x
  have hc := L.mem x
  have hh := (derivative_change C c id U (s := x) hx hc mdifferentiableAt_id da.1).1
  have hd : direction C id x z = (0,a) := (C.push_constant hx a).1
  have he : C.frame hx (L.covariant A D id U x z) = localDerivative C A D id U R x z := by
    have hg := localDerivative_change c C A D id U (s := x) hc hx mdifferentiableAt_id hh
      (symbol_compatible c C K.toFiberDerivative hc hx) z
    rw [c.frame_change C hc hx]
    unfold FiberConnection.covariant
    unfold c
    simp only [id_eq,LinearEquiv.apply_symm_apply]
    exact hg.symm
  apply (C.frame hx).injective
  rw [he,map_add,K.cov_formula C U hx hU,K.covBar_formula C U hx hU]
  have hs : C.partialComponent U true x a + C.partialComponent U false x a =
      fderiv ℝ (C.components U) (C.c x) (0,a) := by
    unfold ProductChart.partialComponent splitC
    simp only [coeff10,coeff01, ↓reduceIte,Bool.false_eq_true]
    rw [← smul_add,sub_add_add_cancel,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  change mder (components C id U) x z + matrix C A D R x (direction C id x z)
    (C.frame hx (U x)) = _
  rw [da.2,hd,vertical_matrix C A D hx,← hs,add_right_comm]
  rfl

end NonlinearBKNMorphism.Vertical.Native
