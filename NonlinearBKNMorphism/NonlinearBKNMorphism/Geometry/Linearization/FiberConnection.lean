import NonlinearBKNMorphism.Geometry.Linearization.LiftBracket

/-!
# The two intrinsic components of the fiber connection

Using only the torsion and Dolbeault identities on scalar functions,
we obtain the two vertical differentiation formulas of Definition 2.14.
In particular, there is no antiholomorphic connection term on the
vertical frame when constructing the pullback in Proposition 2.22.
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

namespace NonlinearBKNMorphism.Linearization.Curved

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
  {A : AlmostConnection P} {D : QuotientDbar P}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]

open NzLean.ComplexGeometry.AssociatedBundle

namespace ProductChart

variable (C : ProductChart P W) {x : X} (U : (y : X) → P.T10 y)

/-- A vertical field viewed in the adapted product coordinates. -/
def components (y : B × W) :=
  readCoord (fiberComponentD B V C.g (C.c.symm y)) (U (C.c.symm y)).val

theorem components_frame (hx : x ∈ C.c.source) :
    C.components U (C.c x) = C.frame hx (U x) := by
  unfold components
  rw [C.c.left_inv hx]
  rfl

theorem components_smooth (hx : x ∈ C.c.source)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) :
    ContDiffAt ℝ ∞ (C.components U) (C.c x) := by
  have d₁ := tangent_eval (C.fiberAt hx) hU.1
  have d₂ := tangent_eval (C.fiberAt hx) hU.2
  have scale {f : X → W} (d : ContMDiffAt IX 𝓘(ℝ,W) ∞ f x) (r : ℂ) :
      ContMDiffAt IX 𝓘(ℝ,W) ∞ (fun y => r • f y) x := by
    let R : W →L[ℝ] W := (r • ContinuousLinearMap.id ℂ W).restrictScalars ℝ
    have dR : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ R (f x) :=
      contMDiffAt_iff_contDiffAt.mpr R.contDiff.contDiffAt
    exact dR.comp x d
  exact contMDiffAt_iff_contDiffAt.mp
    ((scale (d₁.add (scale d₂ Complex.I)) ((2 : ℂ)⁻¹)).comp_of_eq
      (C.invAt (C.c.map_source hx)) (C.c.left_inv hx))

/-- The first derivatives appearing in the two fiber formulas. -/
def partialComponent (p : Bool) (x : X) (a : W) :=
  splitC p (fderiv ℝ (C.components U) (C.c x) (0,a))
    (fderiv ℝ (C.components U) (C.c x) (0,Complex.I • a))

theorem action_component (hx : x ∈ C.c.source)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x)
    (ℓ : W →L[ℂ] ℂ) (a : W) :
    let f := fieldAction B V (fun y => (U y).val) (ℓ ∘ C.g)
    tangentAction B V x (C.constant a x).val f = ℓ (C.partialComponent U true x a) ∧
    tangentAction B V x (C.antiConstant a x).val f = ℓ (C.partialComponent U false x a) := by
  let g := C.components U
  have e : fieldAction B V (fun y => (U y).val) (ℓ ∘ C.g) =ᶠ[𝓝 x] (ℓ ∘ g) ∘ C.c := by
    filter_upwards [C.c.open_source.mem_nhds hx] with y hy
    exact (C.action_frame hy ℓ (U y)).trans (congrArg ℓ (C.components_frame U hy).symm)
  have dg : DifferentiableAt ℝ g (C.c x) :=
    (C.components_smooth U hx hU).differentiableAt (by simp)
  have d := (ℓ.restrictScalars ℝ).hasFDerivAt.comp _ dg.hasFDerivAt
  have df (w : B × W) :
      fderiv ℝ (ℓ ∘ g) (C.c x) w = ℓ (fderiv ℝ g (C.c x) w) :=
    DFunLike.congr_fun d.fderiv w
  have h₁ : mfderiv IX IW C.c x (vr (C.antiConstant a x).val) = (0,a) :=
    (C.push_constant hx a).1
  have h₂ : mfderiv IX IW C.c x (vi (C.antiConstant a x).val) = (0,Complex.I • a) := by
    change mfderiv IX IW C.c _ (-(vi (C.constant a x).val)) = _
    rw [map_neg, (C.push_constant hx a).2]
    exact Prod.ext (neg_zero : -(0 : B) = 0) (neg_neg _)
  constructor
  · rw [C.action_coord hx e d.differentiableAt, (C.push_constant hx a).1,
      (C.push_constant hx a).2,df,df]
    have en : ((0 : B),-(Complex.I • a)) = -((0 : B),Complex.I • a) := by simp
    simp only [en,map_neg,partialComponent,splitC,↓reduceIte,coeff10,map_smul,map_sub,
      smul_eq_mul,g]
    ring
  · rw [C.action_coord hx e d.differentiableAt,h₁,h₂,df,df]
    simp only [partialComponent,splitC,Bool.false_eq_true,↓reduceIte,coeff01,map_smul,
      map_add,smul_eq_mul,g]
    ring

end ProductChart

/-- The intrinsic data used from both type components of a fiber
connection. The Dolbeault condition means that differentiation in an
antiholomorphic direction is the (1,0) projection of the scalar bracket.
The discarded part lies in the actual vertical (0,1) space. -/
structure FiberConnection (P : ComplexFiberBundleOver B V X S Y) extends FiberDerivative P where
  covBar : ∀ x, ((y : X) → P.T10 y) → P.T01 x →ₗ[ℂ] P.T10 x
  dolbeault : ∀ x (Z : (y : X) → P.T01 y) (U : (y : X) → P.T10 y),
    SmoothComplexAt B V (fun y => (Z y).val) x →
    SmoothComplexAt B V (fun y => (U y).val) x →
    ∃ R : P.T01 x, ∀ g : X → ℂ, ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x →
      tangentAction B V x (covBar x U (Z x)).val g + tangentAction B V x R.val g =
        tangentAction B V x (Z x).val (fieldAction B V (fun y => (U y).val) g) -
        tangentAction B V x (U x).val (fieldAction B V (fun y => (Z y).val) g)

namespace FiberConnection

variable (N : FiberConnection P) (C : ProductChart P W)
    {x : X} (U : (y : X) → P.T10 y)

/-- The fiber (0,1) component is ordinary Dolbeault differentiation. -/
theorem covBar_formula (hx : x ∈ C.c.source)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : W) :
    C.frame hx (N.covBar x U (C.antiConstant a x)) =
      C.partialComponent U false x a := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro ℓ
  obtain ⟨R,h⟩ := N.dolbeault x _ U (C.smooth_antiConstant hx a) hU
  have d := h _ (C.smooth_test hx ℓ)
  rwa [C.action_frame hx, C.action_anti hx, add_zero, C.action_anti_field hx,
    sub_zero, (C.action_component U hx hU ℓ a).2] at d

/-- In particular all (0,1) connection coefficients vanish in this
vertical frame. -/
theorem covBar_constant (hx : x ∈ C.c.source) (a b : W) :
    N.covBar x (C.constant b) (C.antiConstant a x) = 0 := by
  apply (C.frame hx).injective
  rw [map_zero]
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro ℓ
  obtain ⟨R,h⟩ := N.dolbeault x _ _ (C.smooth_antiConstant hx a) (C.smooth_constant hx b)
  have d := h _ (C.smooth_test hx ℓ)
  rwa [C.action_frame hx, C.action_anti hx, add_zero, C.action_anti_field hx,
    sub_zero, C.action_constant hx] at d

variable [FiniteDimensional ℂ W]

/-- The (1,0) fiber derivative has exactly the coefficients used by the
nonlinear pullback and the Leibniz term of Definition 2.14. -/
theorem cov_formula (hx : x ∈ C.c.source)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) (a : W) :
    C.frame hx (N.cov x U (C.constant a x)) =
      C.partialComponent U true x a +
        N.symbol C (C.c x) a (C.frame hx (U x)) := by
  rw [N.symbol_eq C hx, N.symmetric C hx]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro ℓ
  have e : C.constant (C.frame hx (U x)) x = U x := by
    rw [C.constant_eq hx, LinearEquiv.symm_apply_apply]
  have d := N.torsion x _ U (C.smooth_constant hx a) hU _ (C.smooth_test hx ℓ)
  rw [C.action_frame hx, map_sub, map_sub, C.action_constant hx,
    sub_zero, (C.action_component U hx hU ℓ a).1] at d
  unfold FiberDerivative.coeff
  rw [e, map_add]
  exact sub_eq_iff_eq_add.mp d

/-- Both parts of the vertical connection on a coordinate field,
allowing the (0,1) direction to be arbitrary. -/
theorem frame_constant (hx : x ∈ C.c.source) (a b : W) (Z : P.T01 x) :
    C.frame hx (N.cov x (C.constant b) (C.constant a x) + N.covBar x (C.constant b) Z) =
      N.symbol C (C.c x) a b := by
  let z : P.T10 x := ⟨barV Z.val, (P.conjugate_mem x _).mpr
    (by rw [barV_barV]; exact Z.property)⟩
  have e : C.antiConstant (C.frame hx z) x = Z := by
    apply Subtype.ext
    change barV (C.constant (C.frame hx z) x).val = Z.val
    rw [C.constant_eq hx, LinearEquiv.symm_apply_apply]
    exact barV_barV Z.val
  rw [← e, N.covBar_constant C hx, add_zero, N.symbol_eq C hx]
  rfl

/-- The vertical part of the section differential can have both types.
In the moving-frame rule for the pullback the antiholomorphic component
drops out, leaving the fiber correction of the descended operator. -/
theorem pullback_formula {s : S} (hs : s ∈ C.domain u)
    (Γ : B × W → W) (p : Bool) (v : B) (σ : B → W) (Z : P.T01 (u.map s)) :
    let t := C.d s
    let ξ := defect p Γ (C.localGraph u) v t
    delta p σ t v - verticalD Γ (C.point u s) (σ t) +
      C.frame (x := u.map s) hs
        (N.cov (u.map s) (C.constant (σ t)) (C.constant ξ (u.map s)) +
          N.covBar (u.map s) (C.constant (σ t)) Z) =
    pullbackD p (N.symbol C) Γ (C.localGraph u) v σ t := by
  dsimp only
  rw [N.frame_constant C hs, ← C.point_eq hs]
  rfl

end FiberConnection

end NonlinearBKNMorphism.Linearization.Curved
