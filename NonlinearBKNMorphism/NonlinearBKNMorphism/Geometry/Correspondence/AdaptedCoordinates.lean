import NonlinearBKNMorphism.Geometry.Correspondence.ProjectedFields

/-!
# Vertical coordinates from an adapted family of charts

At the center the derivative of the chart identifies the kernel of
the projection with the second summand. The vertical complex structure
then makes the identification complex-linear on the (1,0) space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

structure AdaptedCoordinates (H : RealConnection B V P.f) (x : X)
    (U : Opens (B × F)) (ι : Type j) where
  charts : ChartFamily (B × V) X U ι
  center : charts.Covers x
  region : ∀ y, charts.Covers y → P.f y ∈ (chartAt B (P.f x)).source
  saturated : ∀ y, charts.Covers y → ∀ z, P.f z = P.f y → charts.Covers z
  adapt : ∀ i t, t ∈ U → (chartAt B (P.f x)) (P.f (charts.p i t)) =
      (chartAt B (P.f x)) (P.f x) + axisCoord (P.f x) t.1
  hol : ∀ i t, t ∈ U → ∀ v : F,
    D (B × F) (B × V) (charts.p i) t (0,Complex.I • v) =
      (inducedJ P H).J (charts.p i t) (D (B × F) (B × V) (charts.p i) t (0,v))

namespace AdaptedCoordinates

variable (c : AdaptedCoordinates (P := P) H x U ι)

def index : ι := c.center.choose
def point : B × F := c.center.choose_spec.choose

theorem mem : c.point ∈ U := c.center.choose_spec.choose_spec.1

theorem at_center : c.charts.p c.index c.point = x := c.center.choose_spec.choose_spec.2

theorem covers (y : X) (h : P.f y = P.f x) : c.charts.Covers y :=
  c.saturated x c.center y h

def coordinates : RealT B V x ≃ₗ[ℝ] B × F where
  toFun := D (B × V) (B × F) (c.charts.p c.index).symm x
  invFun := D (B × F) (B × V) (c.charts.p c.index) c.point
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by
    have h := c.charts.dp_dq c.mem c.index v
    rw [c.at_center] at h
    exact h
  right_inv v := by
    have h := c.charts.dq_dp c.mem c.index v
    rw [c.at_center] at h
    exact h

theorem projection (v : RealT B V x) : (c.coordinates v).1 = D (B × V) B P.f x v := by
  have h := GeometricData.push_projection (P := P) H (P.f x) c.charts c.region c.adapt
    c.index c.point c.mem v
  rw [c.at_center] at h
  have inj : Function.Injective (axisCoord (B := B) (P.f x)) :=
    Function.LeftInverse.injective (g := fun a => baseAxis (P.f x) a (P.f x))
      (GeometricData.center_axis (P.f x))
  exact inj h.symm

theorem complex (v : F) :
    c.coordinates.symm (0,Complex.I • v) = (inducedJ P H).J x (c.coordinates.symm (0,v)) := by
  have h := c.hol c.index c.point c.mem v
  rw [c.at_center] at h
  exact h

def component (v : verticalSpace B V P.f x) : F := (c.coordinates v.val).2

theorem read (v : verticalSpace B V P.f x) :
    c.coordinates v.val = (0,c.component v) :=
  Prod.ext ((c.projection _).trans v.property) rfl

theorem rotation (v : verticalSpace B V P.f x) :
    c.component (P.J x v) = Complex.I • c.component v := by
  have h := c.complex (c.component v)
  rw [← c.read,c.coordinates.symm_apply_apply,(inducedJ P H).vertical] at h
  exact congrArg Prod.snd ((congrArg c.coordinates h.symm).trans (c.coordinates.apply_symm_apply _))

def linear : P.T10 x →ₗ[ℂ] F where
  toFun v := c.component (realVertical P x v)
  map_add' a b := by
    unfold component
    simp only [realVertical,Submodule.coe_add,vr_add,map_add,Prod.snd_add]
  map_smul' r a := by
    have he : realVertical P x (r • a) =
        r.re • realVertical P x a + r.im • P.J x (realVertical P x a) := by
      rw [← realVertical_I]
      apply Subtype.ext
      change vr (r • a.val) = r.re • vr a.val + r.im • vr (Complex.I • a.val)
      rw [vr_smul, vr_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul,
        zero_sub, smul_neg, sub_eq_add_neg]
    rw [he]
    change (c.coordinates (r.re • (realVertical P x a).val +
      r.im • (P.J x (realVertical P x a)).val)).2 = r • c.component (realVertical P x a)
    rw [map_add,map_smul,map_smul,Prod.snd_add,Prod.smul_snd,Prod.smul_snd]
    change r.re • c.component (realVertical P x a) +
      r.im • c.component (P.J x (realVertical P x a)) = _
    rw [c.rotation,← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]

def frame : P.T10 x ≃ₗ[ℂ] F :=
  LinearEquiv.ofBijective c.linear (by
    constructor
    · intro v w e
      have h : realVertical P x v = realVertical P x w := by
        apply Subtype.ext
        apply c.coordinates.injective
        rw [c.read,c.read]
        exact Prod.ext rfl e
      rw [realVertical_eq, realVertical_eq] at h
      exact (Bochner.graph10_representative x v).symm.trans
        ((congrArg (graph10 P x) h).trans (Bochner.graph10_representative x w))
    · intro v
      let w := c.coordinates.symm (0,v)
      have h : D (B × V) B P.f x w = 0 := by
        rw [← c.projection]
        exact congrArg Prod.fst (c.coordinates.apply_symm_apply (0,v))
      let u : verticalSpace B V P.f x := ⟨w,h⟩
      refine ⟨graph10 P x u, ?_⟩
      change c.component (realVertical P x _) = _
      rw [realVertical_eq, Bochner.realRepresentative_graph10]
      exact congrArg Prod.snd (c.coordinates.apply_symm_apply (0,v)))

theorem vertical (v : P.T10 x) : D (B × V) (B × F) (c.charts.p c.index).symm x
    (realVertical P x v).val = (0,c.frame v) := c.read (realVertical P x v)

variable {m : FiberComoment B V P.f}

open GeometricData

/-- Starting with a saturated adapted chart family, extract the vertical
frame and all the local field coefficients. -/
def geometric [Nontrivial F] (hp : m.Parallel H) (he : Equivariant g m) (hr : FiberReal H m)
    (hH : c.charts.RelativeHol (lifts (P := P) H (P.f x)))
    (hR : c.charts.RelativeHol (generators θ θbar (P.f x)))
    (adapted : ∀ b, m.Admissible (realGenerator θ θbar (P.f x) b) (P.f x))
    (curv : ∀ a b, FiberComoment.along P.f (curvatureAxis H (P.f x) a b) (P.f x) ∈
      m.space (P.f x)) :
    GeometricData g H θ θbar m x U ι :=
  of_projected hp he hr c.charts c.covers c.region c.saturated c.index c.point c.mem
    c.at_center c.frame c.vertical c.hol c.adapt hH hR adapted curv

end AdaptedCoordinates

end NonlinearBKNMorphism.Graphs.Hamiltonian
