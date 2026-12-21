import NonlinearBKNMorphism.Geometry.Linearization.FiberTorsion
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# The two lift conditions via vertical brackets

The two quotient splittings take projectable fields to classes modulo
vertical (0,1) fields. Test the commutator with such fields on scalar
components of the adapted fiber coordinate. This gives the relative
Cauchy–Riemann equations of Proposition 2.22.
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

/-- A projectable smooth lift of a local base field preserves the vertical
(0,1) distribution. The criterion concerns germs of quotient classes
and uses the bracket of the first paper. -/
def PreservesAnti (P : ComplexFiberBundleOver B V X S Y)
    (Q : (y : X) → B → RelativeQuotient P y) : Prop :=
  ∀ (x : X) (a : S → B) (L : (y : X) → ComplexTangent B V y),
    SmoothComplexAt B V L x →
    (∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y) = Q y (a (P.f y))) →
    ∀ Z : (y : X) → P.T01 y, SmoothComplexAt B V (fun y => (Z y).val) x →
      BracketIn B V (fun y => (Z y).val) L x (P.T01 x)

/-- The bracket criterion for the almost connection. -/
abbrev RelativeLift (A : AlmostConnection P) : Prop :=
  PreservesAnti P (fun x b => almostLift P A x b)

/-- The lifting condition on the Dolbeault operator. -/
abbrev Lifting (D : QuotientDbar P) : Prop :=
  PreservesAnti P (fun x b => dbarLift P D x (baseBar b))

namespace ProductChart

variable (C : ProductChart P W) {x : X}

/-- Vertical (0,1) vectors act trivially on adapted coordinate functions. -/
theorem action_anti_field (hx : x ∈ C.c.source) (ℓ : W →L[ℂ] ℂ)
    (Z : (q : X) → P.T01 q) (L : ComplexTangent B V x) :
    tangentAction B V x L
      (fieldAction B V (fun q => (Z q).val) (ℓ ∘ C.g)) = 0 := by
  have e : fieldAction B V (fun q => (Z q).val) (ℓ ∘ C.g) =ᶠ[𝓝 x]
      (fun _ => (0 : ℂ)) ∘ C.c := by
    filter_upwards [C.c.open_source.mem_nhds hx] with q hq
    exact C.action_anti hq ℓ (Z q)
  rw [C.action_coord hx e (differentiableAt_const _),
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) (C.c x)).fderiv]
  change ((0 : ℂ) + Complex.I * 0) / 2 = 0
  simp

/-- The scalar bracket identity annihilates every component of the
antiholomorphic fiber derivative of the lift. -/
theorem dbar_field (hx : x ∈ C.c.source)
    {L : (q : X) → ComplexTangent B V q} {g : B × W → W}
    (dg : DifferentiableAt ℝ g (C.c x))
    (hg : ∀ᶠ y in 𝓝 x, readCoord (fiberComponentD B V C.g y) (L y) = g (C.c y))
    (hb : ∀ Z : (y : X) → P.T01 y, SmoothComplexAt B V (fun y => (Z y).val) x →
      BracketIn B V (fun y => (Z y).val) L x (P.T01 x))
    (a : W) :
    fderiv ℝ g (C.c x) (0,a) + Complex.I • fderiv ℝ g (C.c x) (0,Complex.I • a) = 0 := by
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro ℓ
  obtain ⟨Z,hZ⟩ := hb _ (C.smooth_antiConstant hx a)
  have h := hZ _ (C.smooth_test hx ℓ)
  change tangentAction B V x Z.val (ℓ ∘ C.g) =
    tangentAction B V x (C.antiConstant a x).val (fieldAction B V L (ℓ ∘ C.g)) -
      tangentAction B V x (L x)
        (fieldAction B V (fun y => (C.antiConstant a y).val) (ℓ ∘ C.g)) at h
  have e : fieldAction B V L (ℓ ∘ C.g) =ᶠ[𝓝 x] (ℓ ∘ g) ∘ C.c := by
    filter_upwards [C.c.open_source.mem_nhds hx, hg] with q hq eq
    unfold fieldAction
    rw [C.action_test hq, eq]
    rfl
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
  rw [C.action_anti hx, C.action_anti_field hx, sub_zero, C.action_coord hx e d.differentiableAt,
    h₁,h₂,df,df] at h
  rw [map_add,map_smul,smul_eq_mul]
  exact (div_eq_zero_iff.mp h.symm).resolve_right two_ne_zero

theorem relative_of_bracket (hx : x ∈ C.c.source)
    {L : (q : X) → ComplexTangent B V q} {g : B × W → W}
    (dg : DifferentiableAt ℝ g (C.c x))
    (hg : ∀ᶠ y in 𝓝 x, readCoord (fiberComponentD B V C.g y) (L y) = g (C.c y))
    (hb : ∀ Z : (y : X) → P.T01 y, SmoothComplexAt B V (fun y => (Z y).val) x →
      BracketIn B V (fun y => (Z y).val) L x (P.T01 x)) :
    RelativeAt g (C.c x) := by
  have j := (hasFDerivAt_const (𝕜 := ℝ) (C.c x).1 (C.c x).2).prodMk
    (hasFDerivAt_id (C.c x).2)
  have d := compAtImage dg j rfl
  refine ⟨dg, NonlinearHodge.PaperGeometry.LocalDolbeault.differentiableAt_of_dbar_eq_zero
    d.differentiableAt ?_⟩
  ext a
  have hv (v : W) : fderiv ℝ (fun z => g ((C.c x).1,z)) (C.c x).2 v =
      fderiv ℝ g (C.c x) (0,v) := DFunLike.congr_fun d.fderiv v
  change (2 : ℂ)⁻¹ • (fderiv ℝ (fun z => g ((C.c x).1,z)) (C.c x).2 a +
    Complex.I • fderiv ℝ (fun z => g ((C.c x).1,z)) (C.c x).2 (Complex.I • a)) = 0
  rw [hv,hv,C.dbar_field hx dg hg hb,smul_zero]

local instance realBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- Pass from the quotient splittings themselves to fiberwise holomorphic
coordinate coefficients. The smooth lift is constructed from each
splitting and only its class is used to compute the derivative. -/
theorem field_relative {s : S} (hs : s ∈ C.domain u) (p : Bool)
    (h : PreservesAnti P (liftClass P A D p)) (b : B) :
    RelativeAt (C.field A D p b) (C.point u s) := by
  let a : S → B := fun z => baseD C.d.symm (C.d z) b
  have h₁ : ContMDiffAt IX IB ∞
      (fun y => chartVector ℂ B (P.f (u.map s)) (P.f y) (a (P.f y))) (u.map s) := by
    apply smooth_base_input (e := C.d.symm) (d := C.d) _ _ _ _ b
    · rw [u.right]
      exact C.baseAt (C.in_base hs)
    · rw [u.right]
      exact C.invBaseAt (C.d.map_source (C.in_base hs))
    · rw [u.right]
      filter_upwards [C.d.open_source.mem_nhds (C.in_base hs)] with y hy
      exact C.d.left_inv hy
    · rw [u.right]
      filter_upwards [C.d.open_source.mem_nhds (C.in_base hs)] with y hy
      exact (C.invBaseAt (C.d.map_source hy)).mdifferentiableAt (by simp)
  obtain ⟨L,hL,hq⟩ := splitting_germ A D (a := a ∘ P.f) h₁ p
  have hb := h (u.map s) a L hL hq
  have d := (C.field_smooth A D hs p b).differentiableAt (by simp)
  rw [C.point_eq hs] at d ⊢
  refine C.relative_of_bracket (x := u.map s) hs d ?_ hb
  filter_upwards [C.c.open_source.mem_nhds (show u.map s ∈ C.c.source from hs),hq]
    with y hy hq'
  unfold field coefficient
  rw [C.c.left_inv hy, (C.over y hy).2]
  exact read_same _ (P.J y) (P.square y) _ (C.cr _ hy) (L y)
    (representative P A D p y (a (P.f y)))
    ((quotient_eq_iff _ _ _).mp (hq'.trans (class_eq P A D _ _ _).symm))

end ProductChart

namespace ProductCover

variable {ι : Type*} (F : ProductCover P u ι W)

theorem relative_of_lifts (hA : RelativeLift A) (hD : Lifting D) :
    F.Relative A D := by
  intro i s hi p b
  have h : PreservesAnti P (liftClass P A D p) := by
    cases p
    · exact hD
    · exact hA
  exact ((F.chart i).field_relative hi p h b).fiber

variable [FiniteDimensional ℂ W]

local instance realBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- Descent of the two smooth tensors of Proposition 2.22 from the
bracket conditions and the (1,0) restriction of the torsion-free
connection. Only this restriction enters the chart formula when the
(0,1) part is the fiber Dolbeault operator. -/
theorem second_of_brackets (hA : RelativeLift A) (hD : Lifting D)
    (N : FiberDerivative P) (p q : Bool) :
    let C := F.charts (F.relative_of_lifts hA hD) (N.symbols F)
    ∃! T : Charts.TypedTensor P u p q × Charts.TypedTensor P u p q,
      C.SmoothTensor T.1 ∧ C.SmoothTensor T.2 ∧
      C.RepresentsSecond p q (fun s b c => T.1 s b c) ∧
      C.RepresentsCurvature p q (fun s b c => T.2 s b c) ∧ T.1 = -T.2 :=
  F.second_of_products (F.relative_of_lifts hA hD) (N.symbols F) p q

end ProductCover

end NonlinearBKNMorphism.Linearization.Curved
