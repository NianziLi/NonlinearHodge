import NonlinearBKNMorphism.Geometry.Vertical.FieldChange

/-!
# The vertical covariant derivative on the total space and along maps

A vertical field along a smooth map is read in the actual frame of
the relative tangent bundle. A family of fiber connections satisfying
the ordinary fiber change law determines an intrinsic derivative along
the map. In particular this applies to the identity and to a section.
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


universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (C C' : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)

/-- Frame components of a field along f. -/
def components (s : M) := readCoord (fiberComponentD B V C.g (f s)) (σ s).val

omit [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem components_eq (h : f s ∈ C.c.source) :
    components C f σ s = C.frame h (σ s) := rfl

omit [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem components_change (h : f s ∈ C.c.source) (h' : f s ∈ C'.c.source) :
    components C' f σ s = fderiv ℝ (C.transition C') (C.c (f s)) (0,components C f σ s) := by
  exact (C.frame_change C' h h' (σ s)).trans
    (vertical_eq (C.transition_near C' h h').self_of_nhds _).symm

def direction (s : M) (b : E) : B × W := mfderiv IE IW (C.c ∘ f) s b

omit [IsScalarTower ℝ ℂ W] in
theorem direction_change (h : f s ∈ C.c.source) (h' : f s ∈ C'.c.source)
    (hf : MDifferentiableAt IE IX f s) (b : E) :
    direction C' f s b = fderiv ℝ (exchange C C') (C.c (f s)) (direction C f s b) := by
  have he : C'.c ∘ f =ᶠ[𝓝 s] exchange C C' ∘ (C.c ∘ f) := by
    filter_upwards [hf.continuousAt.eventually (C.c.open_source.mem_nhds h),
      hf.continuousAt.eventually (C'.c.open_source.mem_nhds h')] with t ht ht'
    exact (exchange_chart C C' ht ht').symm
  have e := he.mfderiv_eq (I := IE) (I' := IW)
  have dh := ((C.chartAt h).mdifferentiableAt (by simp)).comp s hf
  have dy : MDifferentiableAt IW IW (exchange C C') ((C.c ∘ f) s) :=
    (exchange_derivative C C' h h').differentiableAt.mdifferentiableAt
  rw [mfderiv_comp s dy dh,mfderiv_eq_fderiv] at e
  exact DFunLike.congr_fun e b

/-- Differentiating the *actual* frame change gives both regularity and the
vertical Hessian correction. -/
theorem derivative_change (h : f s ∈ C.c.source) (h' : f s ∈ C'.c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components C f σ) s) :
    MDifferentiableAt IE 𝓘(ℝ,W) (components C' f σ) s ∧ ∀ b : E,
      mfderiv IE 𝓘(ℝ,W) (components C' f σ) s b =
        verticalD (C.transition C') (C.c (f s)) (mfderiv IE 𝓘(ℝ,W) (components C f σ) s b) +
        fderiv ℝ (fderiv ℝ (C.transition C')) (C.c (f s)) (direction C f s b)
          (0,components C f σ s) := by
  let K := C.transition C'
  let x := C.c (f s)
  let J : M → (B × W) × W := fun t => (C.c (f t), components C f σ t)
  let R : (B × W) × W → W := fun p => fderiv ℝ K p.1 (0,p.2)
  have he : components C' f σ =ᶠ[𝓝 s] R ∘ J := by
    filter_upwards [hf.continuousAt.eventually (C.c.open_source.mem_nhds h),
      hf.continuousAt.eventually (C'.c.open_source.mem_nhds h')] with t ht ht'
    exact components_change C C' f σ ht ht'
  have dh := ((C.chartAt h).mdifferentiableAt (by simp)).comp s hf
  have dj := dh.prodMk_space hσ
  have ej : mfderiv IE 𝓘(ℝ,(B × W) × W) J s =
      (mfderiv IE IW (C.c ∘ f) s).prod (mfderiv IE 𝓘(ℝ,W) (components C f σ) s) := by
    apply HasMFDerivAt.mfderiv
    exact ⟨dj.continuousAt,dh.hasMFDerivAt.2.prodMk hσ.hasMFDerivAt.2⟩
  have dK := ((C.transition_smooth C' h h').fderiv_right
    (m := 1) (by simp)).differentiableAt one_ne_zero
  have dR := (dK.hasFDerivAt.comp (J s)
    (ContinuousLinearMap.fst ℝ (B × W) W).hasFDerivAt).clm_apply
    ((hasFDerivAt_const (0 : B) (J s)).prodMk (ContinuousLinearMap.snd ℝ (B × W) W).hasFDerivAt)
  have dr : MDifferentiableAt 𝓘(ℝ,(B × W) × W) 𝓘(ℝ,W) R (J s) :=
    dR.differentiableAt.mdifferentiableAt
  have drj : MDifferentiableAt IE 𝓘(ℝ,W) (R ∘ J) s := dr.comp s dj
  refine ⟨drj.congr_of_eventuallyEq he,fun b => ?_⟩
  have ec := he.mfderiv_eq (I := IE) (I' := 𝓘(ℝ,W))
  have dj' : MDifferentiableAt IE 𝓘(ℝ,(B × W) × W) J s := dj
  rw [mfderiv_comp s dr dj',mfderiv_eq_fderiv,ej] at ec
  have dR' : fderiv ℝ R (J s) = _ := dR.fderiv
  rw [dR'] at ec
  refine (DFunLike.congr_fun ec b).trans ?_
  exact congrArg (· + _) (vertical_eq (C.transition_near C' h h').self_of_nhds _)

variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- A local formula evaluated along f. -/
def localDerivative (L : B × W → W →L[ℝ] W →L[ℂ] W) (s : M) (b : E) :=
  HAdd.hAdd (α := W) (β := W) (mfderiv IE 𝓘(ℝ,W) (components C f σ) s b)
    (matrix C A D L (f s) (direction C f s b) (components C f σ s))

/-- The local formulas agree across all overlaps. -/
theorem localDerivative_change (h : f s ∈ C.c.source) (h' : f s ∈ C'.c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components C f σ) s)
    {L L' : B × W → W →L[ℝ] W →L[ℂ] W}
    (hl : FiberChange (C.transition C') L L' (C.c (f s)) (C'.c (f s))) (b : E) :
    localDerivative C' A D f σ L' s b =
      verticalD (C.transition C') (C.c (f s)) (localDerivative C A D f σ L s b) := by
  have ec : components C' f σ s =
      verticalD (C.transition C') (C.c (f s)) (components C f σ s) := C.frame_change C' h h' _
  unfold localDerivative
  rw [(derivative_change C C' f σ h h' hf hσ).2 b, direction_change C C' f h h' hf,ec,
    add_assoc,matrix_change C C' A D h h' hl]
  exact (map_add (verticalD (C.transition C') (C.c (f s))) _ _).symm

end NonlinearBKNMorphism.Vertical.Native
