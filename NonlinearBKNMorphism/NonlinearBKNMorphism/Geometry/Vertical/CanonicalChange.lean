import NonlinearBKNMorphism.Geometry.Vertical.AmbientDbar

/-!
# Canonical vertical Dolbeault derivative on all adapted charts

The Hessian error of the zero fiber connection cancels on projection
to type (0,1). Thus no extension of the fiber Christoffel data to a new
chart is needed, even when the charts of the given fiber connection
are not holomorphic coordinates on the total space.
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
open Complex Graphs Subfibrations

universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (C C' : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)


variable [IsManifold 𝓘(ℝ,B) ∞ S]

def defectVector (s : M) (b : E) : W :=
  (direction C f s b).2 - horizontal C A D (direction C f s b).1 (C.c (f s))

/-- The error when the fiber symbols in *both* frames are set to zero. -/
theorem zero_change (h : f s ∈ C.c.source) (h' : f s ∈ C'.c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components C f σ) s) (b : E) :
    localDerivative C' A D f σ 0 s b =
      verticalD (C.transition C') (C.c (f s)) (localDerivative C A D f σ 0 s b) +
      fderiv ℝ (fderiv ℝ (C.transition C')) (C.c (f s))
        (0,defectVector C A D f s b) (0,components C f σ s) := by
  let x := C.c (f s)
  let K := C.transition C'
  let Z := direction C f s b
  let a := components C f σ s
  let F := horizontal C A D Z.1
  let G := horizontal C' A D (fderiv ℂ (C.baseTransition C') x.1 Z.1)
  have hk : ContDiffAt ℝ 2 K x := (C.transition_smooth C' h h').of_le (by simp)
  have hr := C.transition_near C' h h'
  have hd := exchange_derivative C C' h h'
  have hv (w : W) : fderiv ℝ (exchange C C') x (0,w) = (0,verticalD K x w) := by
    unfold x
    rw [hd.fderiv]
    exact Prod.ext (map_zero (fderiv ℂ (C.baseTransition C') (C.c (f s)).1))
      (vertical_eq hr.self_of_nhds w)
  have hg : DifferentiableAt ℝ G (exchange C C' x) := by
    unfold x
    rw [exchange_chart C C' h h']
    exact (horizontal_smooth C' A D h' _).differentiableAt (by simp)
  have hp := lift_prime_change (F := F) hk hr hd.differentiableAt hv
    ((horizontal_smooth C A D h _).differentiableAt (by simp)) hg Z.1
    (horizontal_change C C' A D h h' Z.1) a
  have eb : (direction C' f s b).1 = fderiv ℂ (C.baseTransition C') x.1 Z.1 := by
    rw [direction_change C C' f h h' hf,hd.fderiv]
    rfl
  have ea : components C' f σ s = verticalD K x a := C.frame_change C' h h' _
  have em : matrix C' A D 0 (f s) (direction C' f s b) (components C' f σ s) =
      -(fderiv ℝ (fderiv ℝ K) x (0,a) (Z.1,F x) + verticalD K x (verticalPrime F x a)) := by
    unfold matrix coefficient
    rw [eb,ea,← exchange_chart C C' h h']
    simp only [Pi.zero_apply,_root_.zero_apply,add_zero]
    exact congrArg Neg.neg hp
  have ee : fderiv ℝ (fderiv ℝ K) x Z (0,a) =
      fderiv ℝ (fderiv ℝ K) x (0,a) (Z.1,F x) +
        fderiv ℝ (fderiv ℝ K) x (0,defectVector C A D f s b) (0,a) := by
    have hs := hk.isSymmSndFDerivAt (by simp)
    rw [hs.eq Z,hs.eq (0,defectVector C A D f s b),← map_add]
    congr 1
    change Z = (Z.1,F x) + (0,Z.2-F x)
    simp
  have en : matrix C A D 0 (f s) (direction C f s b) (components C f σ s) =
      -verticalPrime F x a := by simp [matrix,coefficient,F,x,a,Z]
  unfold localDerivative
  rw [(derivative_change C C' f σ h h' hf hσ).2 b,em,en]
  have hh (v w : W) : verticalD K x (v+w) = verticalD K x v + verticalD K x w := map_add _ _ _
  rw [show fderiv ℝ (fderiv ℝ (C.transition C')) (C.c (f s)) (direction C f s b)
    (0,components C f σ s) = _ from ee]
  let v : W := mfderiv IE 𝓘(ℝ,W) (components C f σ) s b
  change verticalD K x v + (fderiv ℝ (fderiv ℝ K) x (0,a) (Z.1,F x) +
    fderiv ℝ (fderiv ℝ K) x (0,defectVector C A D f s b) (0,a)) + _ =
      verticalD K x (v + -verticalPrime F x a) + _
  rw [hh,map_neg]
  abel


variable {b q : E}

omit [IsManifold 𝓘(ℝ,B) ∞ S] [IsScalarTower ℝ ℂ W] in
theorem defect_I (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s)
    (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b)) :
    defectVector C A D f s q = I • defectVector C A D f s b := by
  obtain ⟨hb,hd⟩ := anti_direction C A D f h hf hq
  have he : splitC false (defectVector C A D f s b) (defectVector C A D f s q) = 0 := by
    unfold defectVector
    rw [anti_sub,hd,hb,anti_horizontal C A D (C.c.map_source h),sub_self]
  have hm : defectVector C A D f s b + I • defectVector C A D f s q = 0 :=
    (smul_eq_zero.mp (show (2:ℂ)⁻¹ • (defectVector C A D f s b + I • defectVector C A D f s q) = 0 from he)).resolve_left (by norm_num)
  have hs := congrArg (I • ·) hm
  rw [smul_add,smul_smul,I_mul_I,neg_one_smul,smul_zero,← sub_eq_add_neg] at hs
  exact (sub_eq_zero.mp hs).symm

include A in
/-- Coordinate independence of the canonical operator for arbitrary
antiholomorphic tangent pairs, including those of the total space. -/
theorem canonical_change (h : f s ∈ C.c.source) (h' : f s ∈ C'.c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components C f σ) s)
    (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b)) :
    canonical C' D f σ s b q = verticalD (C.transition C') (C.c (f s))
      (canonical C D f σ s b q) := by
  have h0 (C : ProductChart P W) (hc : f s ∈ C.c.source) :=
    local_anti C A D f σ hc hf hq (R := 0) (by simp)
  have hd := hessian_I ((C.transition_smooth C' h h').of_le (by simp))
    (C.transition_near C' h h') (0,components C f σ s) (defectVector C A D f s b)
  rw [← h0 C' h',← h0 C h,zero_change C C' A D f σ h h' hf hσ,
    zero_change C C' A D f σ h h' hf hσ,defect_I C A D f h hf hq,hd,splitC_add,anti_cancel,
    add_zero]
  exact splitC_map (verticalD (C.transition C') (C.c (f s))).toLinearMap false _ _

namespace FiberConnection
variable (L : FiberConnection P W)

/-- Any product chart may be used, including charts external to the
family in which the original fiber connection was supplied. -/
theorem anti_any_frame (hL : L.FiberDolbeault) (h : f s ∈ C.c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components C f σ) s)
    (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b)) :
    C.frame h (L.anti A D f σ s b q) = canonical C D f σ s b q := by
  have h₀ := L.mem (f s)
  have h₁ := (derivative_change C (L.chart (f s)) f σ h h₀ hf hσ).1
  rw [(L.chart (f s)).frame_change C h₀ h,L.anti_frame A D f σ hL _ h₀ hf h₁ hq]
  exact (canonical_change (L.chart (f s)) C A D f σ h₀ h hf h₁ hq).symm

end FiberConnection

end NonlinearBKNMorphism.Vertical.Native
