import NonlinearBKNMorphism.Geometry.Correspondence.ConjugateSections
import NonlinearBKNMorphism.Geometry.Correspondence.MomentCovariant

/-!
# Comoments of the mixed terms

A parallel comoment pairs with the real brackets defining the two
pseudocurvatures. Alternation and rotation of the directions recover
the real and imaginary parts in the covariant exterior derivative.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance pseudoMomentBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pseudoMomentBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance pseudoMomentBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


namespace AdaptedCoordinates.RealFormData

variable (d : RealFormData P θ)

def realFields (hm : d.InDomain m) (s : S) : d.k s →ₗ[ℝ] m.space s where
  toFun u := ⟨_,hm s u.val u.property⟩
  map_add' u v := by
    apply Subtype.ext
    funext y
    change (realVertical P y.val (u.val y + v.val y)).val =
      ((realVertical P y.val (u.val y)).val : B × V) + (realVertical P y.val (v.val y)).val
    simp only [realVertical,Submodule.coe_add,vr_add]
  map_smul' r u := by
    apply Subtype.ext
    funext y
    change (realVertical P y.val (r • u.val y)).val =
      r • ((realVertical P y.val (u.val y)).val : B × V)
    rw [← Complex.coe_smul]
    simp only [realVertical,Submodule.coe_smul_of_tower,vr_smul,Complex.ofReal_re,
      Complex.ofReal_im,zero_smul,sub_zero]

def realMoment (hm : d.InDomain m) (x : X) : d.k (P.f x) →ₗ[ℝ] ℝ :=
  (m.μ x).comp (d.realFields hm (P.f x))

variable (hm : d.InDomain m) (hp : d.Preserves H) (hμ : m.Parallel H)

def axisSection (hp : d.Preserves H) (s : S) (a b : B) : d.k s :=
  ⟨_,d.bracket_mem hp s a b⟩

def axisMoment (hm : d.InDomain m) (hp : d.Preserves H) (x : X) (a b : B) : ℝ :=
  d.realMoment hm x (d.axisSection hp (P.f x) a b)

include hμ in
theorem axisMoment_eq (x : X) (a b : B) :
    d.axisMoment hm hp x a b = m.value (d.realDerivative H (P.f x) a b) x := by
  let s := P.f x
  have h := (hμ s a _ ((d.domain hm).admissible H d.smooth s b) x (mem_chart_source B s)).1
  rw [FiberComoment.value_eq m (d.realDerivative H (P.f x) a b) h]
  apply congrArg (m.μ x)
  apply Subtype.ext
  funext y
  change (realVertical P y.val (d.bracketSection H s a b y)).val =
    d.realDerivative H s a b y.val
  rw [realVertical_eq,bracketSection,Bochner.realRepresentative_graph10]
  have hv : D (B × V) B P.f y.val (d.realDerivative H s a b y.val) = 0 :=
    m.vertical s _ h y
  change d.realDerivative H s a b y.val -
    H.lift y.val (D (B × V) B P.f y.val (d.realDerivative H s a b y.val)) =
      d.realDerivative H s a b y.val
  rw [hv,map_zero,sub_zero]

include hμ in
theorem axisMoment_derivative (x : X) (a b : B) :
    d.axisMoment hm hp x a b =
      D (B × V) ℝ (m.value (realGenerator θ d.conjugate (P.f x) b)) x (H.lift x a) := by
  rw [d.axisMoment_eq hm hp hμ]
  have h := (hμ (P.f x) a _ ((d.domain hm).admissible H d.smooth (P.f x) b) x
    (mem_chart_source B (P.f x))).2
  have e := center_axis (P.f x) a
  rw [show axisCoord (P.f x) a = a from
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := P.f x)) a] at e
  rw [horizontalAxis,e] at h
  exact h.symm

include hμ in
theorem axisMoment_kBracket (x : X) (a b : B) :
    m.value (kBracket H θ d.conjugate (P.f x) a b) x = -2 * d.axisMoment hm hp x a b := by
  let s := P.f x
  let W := realGenerator θ d.conjugate s b
  have e : kAxis θ d.conjugate s b = (-2 : ℝ) • W := by
    funext y
    rw [kAxis,kField_neg,Pi.smul_apply,neg_smul,two_smul]
    rfl
  have h := (hμ s a _ ((d.domain hm).admissible H d.smooth s b) x (mem_chart_source B s)).1
  have k := (hμ s a _ ((d.domain hm).kAxis_admissible H d.smooth s b) x
    (mem_chart_source B s)).1
  rw [d.axisMoment_eq hm hp hμ,FiberComoment.value_eq m (d.realDerivative H (P.f x) a b) h,
    FiberComoment.value_eq m (kBracket H θ d.conjugate (P.f x) a b) k,
    ← smul_eq_mul,← map_smul]
  apply congrArg (m.μ x)
  apply Subtype.ext
  funext y
  have hy : P.f y.val ∈ (chartAt B s).source := by rw [y.property]; exact mem_chart_source B s
  have hW := (realGenerator_smooth (θ := θ) H d.smooth s b y.val hy).mdifferentiableAt (by simp)
  change mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H s a) (kAxis θ d.conjugate s b) y.val = _
  rw [e]
  exact mlieBracket_const_smul_right hW

include hμ in
theorem covariant_axes (x : X) (a b : B) :
    kCovariant H θ d.conjugate m x a b =
      -2 * (d.axisMoment hm hp x a b - d.axisMoment hm hp x b a) := by
  rw [kCovariant,d.axisMoment_kBracket hm hp hμ,d.axisMoment_kBracket hm hp hμ,mul_sub]

def momentRe (hm : d.InDomain m) (hp : d.Preserves H) (x : X) (a b : B) :=
  d.realMoment hm x ⟨_,(d.parts_mem hp (P.f x) a b).1⟩

def momentIm (hm : d.InDomain m) (hp : d.Preserves H) (x : X) (a b : B) :=
  d.realMoment hm x ⟨_,(d.parts_mem hp (P.f x) a b).2⟩

theorem momentRe_eq (x : X) (a b : B) :
    d.momentRe hm hp x a b =
      (2 : ℝ)⁻¹ * (-d.axisMoment hm hp x a b -
        d.axisMoment hm hp x (Complex.I • a) (Complex.I • b)) := by
  change d.realMoment hm x ((2 : ℝ)⁻¹ • (-d.axisSection hp (P.f x) a b -
    d.axisSection hp (P.f x) (Complex.I • a) (Complex.I • b))) = _
  rw [map_smul,map_sub,map_neg]
  rfl

theorem momentIm_eq (x : X) (a b : B) :
    d.momentIm hm hp x a b =
      (2 : ℝ)⁻¹ * (d.axisMoment hm hp x a (Complex.I • b) -
        d.axisMoment hm hp x (Complex.I • a) b) := by
  change d.realMoment hm x ((2 : ℝ)⁻¹ • (d.axisSection hp (P.f x) a (Complex.I • b) -
    d.axisSection hp (P.f x) (Complex.I • a) b)) = _
  rw [map_smul,map_sub]
  rfl

include hμ in
theorem covariant_mixed (x : X) (a b : B) :
    let L := kCovariant H θ d.conjugate m x
    L a b + L (Complex.I • a) (Complex.I • b) =
      4 * (d.momentRe hm hp x a b - d.momentRe hm hp x b a) ∧
    L a (Complex.I • b) - L (Complex.I • a) b =
      -4 * (d.momentIm hm hp x a b + d.momentIm hm hp x b a) := by
  dsimp only
  simp only [d.covariant_axes hm hp hμ,d.momentRe_eq,d.momentIm_eq]
  constructor <;> ring

include hμ in
theorem covariant_diagonal (x : X) (a : B) :
    kCovariant H θ d.conjugate m x a (Complex.I • a) =
      -4 * d.momentIm hm hp x a a := by
  rw [d.covariant_axes hm hp hμ,d.momentIm_eq]
  ring

include hμ in
theorem difference_eq_moment (hl : RelativeLaw g m)
    (c : GeneratorAction g H θ d.conjugate m) (x : X) (a : B) :
    c.difference x a = -4 * d.momentIm hm hp x a a := by
  rw [← GeneratorAction.covariant_difference (d.domain hm) hl hμ c,
    d.covariant_diagonal hm hp hμ]

end AdaptedCoordinates.RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian
