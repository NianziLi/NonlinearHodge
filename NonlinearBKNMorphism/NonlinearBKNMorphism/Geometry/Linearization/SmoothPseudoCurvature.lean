import NonlinearBKNMorphism.Geometry.Linearization.MixedTensor

/-!
# Smooth pseudo-curvature tensors on the pullback of the vertical tangent bundle

Smoothness is checked on the continuous bilinear representatives, in
every base and fiber trivialization of a product chart. The proof does
not use smoothness of the chosen auxiliary fiber connection.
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
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.ComplexGeometry.AssociatedBundle
open private smooth_of_columns from NonlinearBKNMorphism.Geometry.Linearization.SmoothSecond

namespace PseudoCurvature

local instance pseudoBilinearRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance pseudoWedgeRank : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

variable {q : Bool} (C : ProductChart P V)

/-- The ordinary operator-valued coordinates of a mixed or pure tensor. -/
def atPoint (T : Charts.TypedTensor P u true q) (hs : s ∈ C.domain u) :
    B →L[ℝ] B →L[ℝ] V := by
  let R := C.frame (x := u.map s) hs
  let E := (C.baseFrame (C.in_base hs)).symm
  have cv (r : ℝ) (b : B) : r • b = (r : ℂ) • b := (IsScalarTower.algebraMap_smul ℂ r b).symm
  have cw (r : ℝ) (w : V) : (r : ℂ) • w = r • w := IsScalarTower.algebraMap_smul ℂ r w
  have cr (p : Bool) (r : ℝ) : twist p r = (r : ℂ) := by cases p <;> simp [twist]
  exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun b => LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
      toFun := fun c => R (T s (E b) (E c))
      map_add' := by intro c d; rw [map_add,map_add,map_add]
      map_smul' := by
        intro r c
        rw [cv,map_smul,map_smulₛₗ,cr,map_smul,cw]
        rfl }
    map_add' := by
      intro b d
      ext c : 1
      change R (T s (E (b+d)) (E c)) = R (T s (E b) (E c)) + R (T s (E d) (E c))
      rw [map_add,map_add,LinearMap.add_apply,map_add]
    map_smul' := by
      intro r b
      ext c : 1
      change R (T s (E (r • b)) (E c)) = r • R (T s (E b) (E c))
      rw [cv,map_smul,map_smulₛₗ,cr,LinearMap.smul_apply,map_smul,cw] }

def coordinates (T : Charts.TypedTensor P u true q) (y : B) : B →L[ℝ] B →L[ℝ] V := by
  classical
  exact if h : C.d.symm y ∈ C.domain u then atPoint C T h else 0

def Smooth (T : Charts.TypedTensor P u true q) : Prop :=
  ∀ (C : ProductChart P V) (s : S), s ∈ C.domain u →
    ContDiffAt ℝ ∞ (coordinates C T) (C.d s)

theorem smooth_criterion (T : Charts.TypedTensor P u true q)
    (f : ProductChart P V → B → B → B → V)
    (he : ∀ (C : ProductChart P V) s (hs : s ∈ C.domain u) a b,
      C.frame (x := u.map s) hs (T s a b) =
        f C (C.baseFrame (C.in_base hs) a) (C.baseFrame (C.in_base hs) b) (C.d s))
    (hd : ∀ (C : ProductChart P V) s, s ∈ C.domain u → ∀ a b,
      ContDiffAt ℝ ∞ (f C a b) (C.d s)) : Smooth T := by
  intro C s hs
  apply smooth_of_columns
  intro a
  apply smooth_of_columns
  intro b
  apply (hd C s hs a b).congr_of_eventuallyEq
  filter_upwards [C.graph_near hs] with y hy
  rw [coordinates,dite_eq_left hy.1]
  let E := C.baseFrame (C.in_base hy.1)
  have e := he C _ hy.1 (E.symm a) (E.symm b)
  unfold E at e
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at e
  exact e.trans (congrArg (f C a b) hy.2)

variable (u : SmoothSection B V P.f) (A : AlmostConnection P) (hD : Lifting D)
    (N : FiberConnection P) (hθ : RelativeField θ)

include N in
theorem smooth_mixed : Smooth (mixed u A hD hθ) :=
  smooth_criterion _ (fun C => C.mixedLocal D θ u)
    (fun C _ hs => mixed_read u A hD hθ N C hs)
    (fun C _ hs => C.mixed_smooth A hD hθ hs)

/-- A bilinear presentation of the vertical bracket by a torsion-free connection. -/
def pureTensor : Charts.TypedTensor P u true true :=
  fun s =>
    let x := u.map s
    let L := N.linearized hθ x
    let H := θ.field x
    { toFun := fun a => (L.flip (H a)) - ((L a).comp H)
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro c
        change L c (H (a+b)) - L (a+b) (H c) =
          L c (H a) - L a (H c) + (L c (H b) - L b (H c))
        rw [map_add,map_add,map_add,LinearMap.add_apply]
        abel
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro c
        change L c (H (r • a)) - L (r • a) (H c) = r • (L c (H a) - L a (H c))
        rw [map_smul,map_smul,map_smul,LinearMap.smul_apply,smul_sub] }

private theorem pure_wedge (s : S) (a b : B) :
    N.wedge hθ (u.map s) a b = -pureTensor u N hθ s a b :=
  (neg_sub _ _).symm

def pureLocal (θ : AlmostHiggsField P) (a b t : B) : V :=
  chartCurvature true true (C.higgsLocal θ a) (C.higgsLocal θ b)
    (t,C.localGraph u t) 0 0

theorem pure_read (hs : s ∈ C.domain u) (a b : B) :
    C.frame (x := u.map s) hs (pureTensor u N hθ s a b) =
      pureLocal C u θ (C.baseFrame (C.in_base hs) a) (C.baseFrame (C.in_base hs) b)
        (C.d s) := by
  let E := C.baseFrame (C.in_base hs)
  have h := N.wedge_section hθ C hs (E a) (E b)
  have e (a : B) : C.argument (E a) s = a := C.argument_center _ _
  rw [e,e,pure_wedge u N hθ,map_neg,neg_inj] at h
  have hz (f : B → V) : delta true f (C.d s) 0 = 0 := by simp [delta,splitC,coeff10]
  rw [pureLocal,chartCurvature,hz,hz,sub_zero,zero_add]
  exact h

/-- The bracket of the two fiber vector fields, defined without any
auxiliary connection or reference to a linearization. -/
def bracketValue (θ : AlmostHiggsField P) (hs : s ∈ C.domain u) (a b : B) : P.T10 (u.map s) :=
  let E := C.baseFrame (C.in_base hs)
  (C.frame (x := u.map s) hs).symm
    (fieldBracket (fun z => C.higgsLocal θ (E a) (C.d s,z))
      (fun z => C.higgsLocal θ (E b) (C.d s,z)) (C.localGraph u (C.d s)))

theorem bracket_eq (hs : s ∈ C.domain u) (a b : B) :
    bracketValue C u θ hs a b = pureTensor u N hθ s a b := by
  have hz (f : B → V) : delta true f (C.d s) 0 = 0 := by simp [delta,splitC,coeff10]
  apply (C.frame (x := u.map s) hs).injective
  unfold bracketValue
  dsimp only
  rw [LinearEquiv.apply_symm_apply,pure_read C u N hθ hs,pureLocal,
    chartCurvature,hz,hz,sub_zero,zero_add]

theorem wedge_identity (hs : s ∈ C.domain u) (a b : B) :
    N.linearized hθ (u.map s) a (higgsRestriction P u θ s b) -
      N.linearized hθ (u.map s) b (higgsRestriction P u θ s a) =
    -bracketValue C u θ hs a b := by
  rw [bracket_eq C u N hθ hs]
  exact pure_wedge u N hθ s a b

theorem smooth_pure : Smooth (pureTensor u N hθ) := by
  apply smooth_criterion _ (fun C => pureLocal C u θ) (fun C _ hs => pure_read C u N hθ hs)
  intro C s hs a b
  have hg := C.higgs_smooth θ (x := u.map s) hs a
  have hh := C.higgs_smooth θ (x := u.map s) hs b
  rw [← C.point_eq hs] at hg hh
  have d := (term_smooth hg hh true 0).sub (term_smooth hh hg true 0)
  have g : ContDiffAt ℝ ∞ (fun y => (y,C.localGraph u y)) (C.d s) :=
    contDiffAt_id.prodMk (C.graph_smooth hs)
  apply (d.comp (C.d s) g).congr_of_eventuallyEq
  filter_upwards [C.graph_near hs] with y hy
  have h₁ := C.higgs_relative hθ (x := u.map (C.d.symm y)) hy.1 a
  have h₂ := C.higgs_relative hθ (x := u.map (C.d.symm y)) hy.1 b
  rw [← C.point_eq hy.1] at h₁ h₂
  have h := curvature_real h₁ h₂ true true 0 0
  rw [hy.2] at h
  exact h

end PseudoCurvature
end NonlinearBKNMorphism.Linearization.Curved
