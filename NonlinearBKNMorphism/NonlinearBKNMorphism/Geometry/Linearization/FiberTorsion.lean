import NonlinearBKNMorphism.Geometry.Linearization.FiberBracket

/-!
# Fiber Christoffel symbols from torsion

Evaluation on the commutator of scalar derivations in the first paper
gives the symmetry and transition law of the fiber coefficients. Only
the (1,0) restriction of the fiber connection is needed in this calculation.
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

namespace ProductChart

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem d_evaluate {K : B × W → W} {y : B × W}
    (h : ContDiffAt ℝ ∞ K y) (w : B × W) :
    DifferentiableAt ℝ (fun t => fderiv ℝ K t w) y ∧
    ∀ a, fderiv ℝ (fun t => fderiv ℝ K t w) y a =
      fderiv ℝ (fderiv ℝ K) y a w := by
  have d := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have e := d.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
  refine ⟨e.differentiableAt,fun a => (DFunLike.congr_fun e.fderiv a).trans ?_⟩
  simp

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem fiber_hessian {K : B × W → W} {y : B × W}
    (h : ContDiffAt ℝ ∞ K y) (hv : ∀ᶠ t in 𝓝 y, RelativeAt K t) (a b : W) :
    fderiv ℝ (fderiv ℝ K) y (0,Complex.I • a) (0,b) =
      Complex.I • fderiv ℝ (fderiv ℝ K) y (0,b) (0,a) := by
  have e : (fun t => fderiv ℝ K t (0,Complex.I • a)) =ᶠ[𝓝 y]
      fun t => Complex.I • fderiv ℝ K t (0,a) := by
    filter_upwards [hv] with ⟨t,z⟩ ht
    rw [vertical_eq ht, vertical_eq ht, map_smul]
  have d := ((d_evaluate h (0,a)).1.hasFDerivAt.const_smul Complex.I).fderiv
  have de := DFunLike.congr_fun ((e.fderiv_eq (𝕜 := ℝ)).trans d) (0,b)
  rw [(d_evaluate h _).2, smul_apply, (d_evaluate h _).2] at de
  rw [(h.isSymmSndFDerivAt (by simp)).eq]
  exact de

variable (C C' : ProductChart P W) {x : X}

/-- An iterated action on a coordinate function in a different chart is
the Hessian of the transition, with no correction in the vertical slots. -/
theorem action_transition (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source)
    (ℓ : W →L[ℂ] ℂ) (a b : W) :
    tangentAction B V x (C.constant a x).val
      (fieldAction B V (fun q => (C.constant b q).val) (ℓ ∘ C'.g)) =
    ℓ (fderiv ℝ (fderiv ℝ (C.transition C')) (C.c x) (0,b) (0,a)) := by
  let K := C.transition C'
  have h : ContDiffAt ℝ ∞ K (C.c x) := C.transition_smooth C' hx hx'
  let d := fun y => fderiv ℝ K y (0,b)
  have e : fieldAction B V (fun q => (C.constant b q).val) (ℓ ∘ C'.g) =ᶠ[𝓝 x]
      (ℓ ∘ d) ∘ C.c := by
    filter_upwards [C.c.open_source.mem_nhds hx,C'.c.open_source.mem_nhds hx'] with q hq hq'
    unfold fieldAction
    rw [C'.action_frame hq', C.frame_change C' hq hq', C.frame_constant hq]
    exact congrArg ℓ (vertical_eq (C.transition_near C' hq hq').self_of_nhds b).symm
  have dd := (ℓ.restrictScalars ℝ).hasFDerivAt.comp (C.c x)
    (d_evaluate h (0,b)).1.hasFDerivAt
  have df (w : B × W) : fderiv ℝ (ℓ ∘ d) (C.c x) w =
      ℓ (fderiv ℝ (fderiv ℝ K) (C.c x) w (0,b)) :=
    (DFunLike.congr_fun dd.fderiv w).trans (congrArg ℓ ((d_evaluate h _).2 w))
  rw [C.action_coord hx e dd.differentiableAt, (C.push_constant hx a).1,
    (C.push_constant hx a).2, df, df]
  have en : ((0 : B),-(Complex.I • a)) = -((0 : B),Complex.I • a) := by simp
  rw [en, map_neg, neg_apply, fiber_hessian h
    (C.transition_near C' hx hx'), map_neg, map_smul, smul_eq_mul,
    (h.isSymmSndFDerivAt (by simp)).eq (0,a) (0,b)]
  change (ℓ _ + Complex.I * -(Complex.I * ℓ _)) / 2 = ℓ (fderiv ℝ (fderiv ℝ K) _ _ _)
  rw [mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

end ProductChart

/-- The (1,0) restriction of a torsion-free fiber connection. We retain
only linearity in the direction and the torsion identity on smooth germs.
The latter uses the scalar convention in `BracketIn` for the bracket.
All quantities here are independent of the choice of chart. -/
structure FiberDerivative (P : ComplexFiberBundleOver B V X S Y) where
  cov : ∀ x, ((y : X) → P.T10 y) → P.T10 x →ₗ[ℂ] P.T10 x
  torsion : ∀ x (Z U : (y : X) → P.T10 y),
    SmoothComplexAt B V (fun y => (Z y).val) x →
    SmoothComplexAt B V (fun y => (U y).val) x →
    ∀ g : X → ℂ, ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x →
      tangentAction B V x (cov x U (Z x) - cov x Z (U x)).val g =
        tangentAction B V x (Z x).val (fieldAction B V (fun y => (U y).val) g) -
        tangentAction B V x (U x).val (fieldAction B V (fun y => (Z y).val) g)

namespace FiberDerivative

variable (D : FiberDerivative P) (C C' : ProductChart P W) {x : X}

/-- Differentiate a coordinate field and read the result in the same frame. -/
def coeff (hx : x ∈ C.c.source) (a b : W) : W :=
  C.frame hx (D.cov x (C.constant b) (C.constant a x))

variable [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem symmetric (hx : x ∈ C.c.source) (a b : W) :
    D.coeff C hx a b = D.coeff C hx b a := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro ℓ
  have h := D.torsion x _ _ (C.smooth_constant hx a) (C.smooth_constant hx b) _
    (C.smooth_test hx ℓ)
  rw [C.action_frame hx, map_sub, map_sub, C.action_constant hx,
    C.action_constant hx, sub_zero] at h
  exact sub_eq_zero.mp h

omit [FiniteDimensional ℂ W] in
theorem add (hx : x ∈ C.c.source) (a b c : W) :
    D.coeff C hx (a+b) c = D.coeff C hx a c + D.coeff C hx b c := by
  simp only [coeff,C.constant_eq hx,map_add]

omit [FiniteDimensional ℂ W] in
theorem smul (hx : x ∈ C.c.source) (r : ℂ) (a b : W) :
    D.coeff C hx (r • a) b = r • D.coeff C hx a b := by
  simp only [coeff,C.constant_eq hx,map_smul]

/-- Symmetry transfers linearity of the direction to the field slot. -/
def symbolAt (hx : x ∈ C.c.source) : W →L[ℂ] W →L[ℂ] W :=
  let q := LinearMap.mk₂ ℂ (D.coeff C hx) (D.add C hx) (D.smul C hx)
    (fun a b c => by rw [D.symmetric C hx a, D.add, D.symmetric C hx b, D.symmetric C hx c])
    (fun r a b => by rw [D.symmetric C hx a, D.smul, D.symmetric C hx b])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp q)

/-- Values away from the coordinate neighborhood will never be used. -/
def symbol (y : B × W) : W →L[ℂ] W →L[ℂ] W := by
  classical
  exact if h : C.c.symm y ∈ C.c.source then D.symbolAt C h else 0

theorem symbol_eq (hx : x ∈ C.c.source) (a b : W) :
    D.symbol C (C.c x) a b = D.coeff C hx a b := by
  classical
  unfold symbol
  rw [C.c.left_inv hx, dite_eq_left hx]
  rfl

omit [FiniteDimensional ℂ W] in
/-- Apply torsion to fields constant in different charts. In the second
chart the field from the first chart contributes the derivative of the
transition matrix. -/
theorem transform (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (a b : W) :
    let K := C.transition C'
    let J := verticalD K (C.c x)
    fderiv ℝ (fderiv ℝ K) (C.c x) (0,b) (0,a) +
        D.coeff C' hx' (J a) (J b) =
      J (D.coeff C hx a b) := by
  let J := verticalD (C.transition C') (C.c x)
  have he (w : W) : C'.constant (J w) x = C.constant w x := by
    apply (C'.frame hx').injective
    rw [C'.frame_constant hx', C.frame_change C' hx hx', C.frame_constant hx]
  dsimp only
  rw [D.symmetric C' hx']
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro ℓ
  have h := D.torsion x _ _ (C'.smooth_constant hx' (J a)) (C.smooth_constant hx b) _
    (C'.smooth_test hx' ℓ)
  rw [C'.action_frame hx', map_sub, C'.action_constant hx', sub_zero,
    he a, C.action_transition C' hx hx', C.frame_change C' hx hx', map_sub] at h
  rw [map_add, ← h]
  unfold coeff
  rw [he b, sub_add_cancel]

variable {ι : Type*} (F : ProductCover P u ι W)

theorem christoffel (i j : ι) (s : S) (hi : s ∈ (F.chart i).domain u)
    (hj : s ∈ (F.chart j).domain u) :
    Christoffel ((F.chart i).transition (F.chart j)) (D.symbol (F.chart i))
      (D.symbol (F.chart j)) ((F.chart i).d s) ((F.chart j).d s)
        ((F.chart i).localGraph u ((F.chart i).d s)) := by
  let C := F.chart i
  let C' := F.chart j
  have h₁ : C.point u s = C.c (u.map s) := C.point_eq hi
  have h₂ : (C'.d s,C.transition C' (C.c (u.map s))) = C'.c (u.map s) := by
    apply Prod.ext
    · change C'.d s = _
      rw [(C'.over _ hj).2,u.right]
    · change C'.g (C.c.symm (C.c (u.map s))) = _
      rw [C.c.left_inv hi]
  intro a b
  change fderiv ℝ (fderiv ℝ (C.transition C')) (C.point u s) (0,b) (0,a) +
      D.symbol C' (C'.d s,C.transition C' (C.point u s))
        (verticalD (C.transition C') (C.point u s) a)
        (verticalD (C.transition C') (C.point u s) b) =
    verticalD (C.transition C') (C.point u s) (D.symbol C (C.point u s) a b)
  rw [h₁, h₂, D.symbol_eq C' hj, D.symbol_eq C hi]
  exact D.transform C C' hi hj a b

/-- Supply all fiber symbols and their compatibility to the descent theorem. -/
def symbols : F.Symbols where
  value i := D.symbol (F.chart i)
  symmetric i s hi a b := by
    rw [(F.chart i).point_eq hi, D.symbol_eq _ hi, D.symbol_eq _ hi]
    exact D.symmetric _ hi a b
  compatible := D.christoffel F

end FiberDerivative

end NonlinearBKNMorphism.Linearization.Curved
