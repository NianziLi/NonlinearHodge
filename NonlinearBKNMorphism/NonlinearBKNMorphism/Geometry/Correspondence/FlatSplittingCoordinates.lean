import NonlinearBKNMorphism.Geometry.Correspondence.MatrixGauge
import NonlinearBKNMorphism.Geometry.AssociatedBundles.RelativeHolomorphicityOfAssociatedLifts
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultGraphComplexStructure

/-!
# Reduced complex structure and Higgs field in flat coordinates

Write the reduced horizontal lift as the flat lift minus a vertical
displacement. Its induced complex structure has graph coefficient the
negative antilinear part of the displacement. The real Higgs field is
the linear part, with positive sign.
-/

noncomputable section

namespace NonlinearBKNMorphism.Graphs

open Sections
open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

open ComplexFiberBundle.Geometry.DolbeaultOperators

open NonlinearHodge.PaperGeometry NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- Extract the real Higgs vector from the total vertical displacement. -/
theorem realHiggs_from_shift (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (x : X) (b : B) :
    ((realHiggs P θ).theta x b).val =
      (2 : ℝ)⁻¹ • (realShift P θ θbar x b -
        (inducedJ P H).J x (realShift P θ θbar x (Complex.I • b))) := by
  have rot (a : P.T10 x) :
      splitJ P H x (vi a.val) = vr a.val := by
    obtain ⟨k,hk⟩ := a.property
    rw [hk]
    change splitJ P H x (-(P.J x k).val) = k.val
    rw [map_neg,splitJ_vertical,P.square,Submodule.coe_neg,neg_neg]
  change vr (θ.field x b).val = (2 : ℝ)⁻¹ •
    (realShift P θ θbar x b - splitJ P H x (realShift P θ θbar x (Complex.I • b)))
  rw [realShift_I,map_add,map_neg,rot,rot]
  change vr (θ.field x b).val = (2 : ℝ)⁻¹ •
    ((vr (θ.field x b).val + vr (θbar x (baseBar b)).val) -
      (-vr (θ.field x b).val + vr (θbar x (baseBar b)).val))
  module

private theorem graph_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (a b w : E) :
    Complex.I • w - (2 : ℝ) • (Complex.I • -coeff01 a b) =
      Complex.I • (w + a) - b := by
  have hh : (2 : ℝ) • coeff01 a b = a + Complex.I • b := by
    have h2 (z : E) : (2 : ℝ) • z = (2 : ℂ) • z := by rw [two_smul,two_smul]
    rw [h2,coeff01,smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]
  rw [smul_neg,smul_neg,sub_neg_eq_add,smul_comm (2 : ℝ) Complex.I,hh,smul_add,
    smul_smul,Complex.I_mul_I,neg_one_smul,smul_add]
  abel

private theorem graph_velocity {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J : D × E →ₗ[ℝ] D × E) (H : D →ₗ[ℝ] D × E) (G : E →L[ℝ] D × E)
    (α : D →L[ℝ] E)
    (hl : ∀ v, J (H v) = H (Complex.I • v))
    (hg : ∀ w, J (G w) = G (Complex.I • w))
    (hα : ∀ v, H v = (v,0) - G (α v)) (v : D) (w : E) :
    J ((v,0) + G w) = (Complex.I • v,0) + G
      (Complex.I • w - (2 : ℝ) • (Complex.I • -coeff01 (α v) (α (Complex.I • v)))) := by
  have hs : (v,0) + G w = H v + G (w + α v) := by
    rw [hα,map_add]
    abel
  rw [hs,map_add,hl,hg,hα,graph_block,map_sub]
  abel

private theorem linear_velocity {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (G : E →L[ℝ] D × E) (a b : E) :
    (2 : ℝ)⁻¹ • (G a - G (Complex.I • b)) = ((0,0) : D × E) + G (coeff10 a b) := by
  have h2 (z : E) : (2 : ℝ)⁻¹ • z = (2 : ℂ)⁻¹ • z := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change ((↑((2 : ℝ)⁻¹)) : ℂ) • z = _
    rw [Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [show ((0,0) : D × E) = 0 from rfl,zero_add,← map_sub,← map_smul,h2,coeff10]

end NonlinearBKNMorphism.Graphs

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open NzLean.ComplexGeometry.AssociatedBundle
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open Sections

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]
    (p : PathCover K) (y : L.Y.carrier)

local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Q" => monodromyBundle L

/-- The fiber component of the flat product velocity. -/
def fiberVelocity : V →L[ℝ] B × V :=
  mfderiv 𝓘(ℝ,V) 𝓘(ℝ,B × V) ((atlas K).point L p) y

theorem fiberVelocity_apply (w : V) :
    fiberVelocity L p y w = ((development K L).vf p y w).val := rfl

/-- Infinitesimal flat coordinates at a fixed lift of a suspension point. -/
def flatVelocity : B × V →L[ℝ] B × V :=
  (ContinuousLinearMap.inl ℝ B V).comp (ContinuousLinearMap.fst ℝ B V) +
    (fiberVelocity L p y).comp (ContinuousLinearMap.snd ℝ B V)

omit [Nonempty L.Y.carrier] in
theorem flatVelocity_apply (z : B × V) :
    flatVelocity L p y z = ((z.1,0) : B × V) + fiberVelocity L p y z.2 := rfl

theorem splitJ_fiberVelocity (H : RealConnection B V (monodromyBundle L).f) (w : V) :
    (inducedJ Q H).J ((atlas K).point L p y) (fiberVelocity L p y w) =
      fiberVelocity L p y (Complex.I • w) :=
  ((inducedJ Q H).vertical ((atlas K).point L p y) ((development K L).vf p y w)).trans
    (congrArg Subtype.val ((development K L).vf_complex p y w).symm)

theorem inducedJ_flat_velocity (α : B →L[ℝ] V) (H : RealConnection B V (monodromyBundle L).f)
    (hα : ∀ v, H.lift ((atlas K).point L p y) v = ((v,0) : B × V) - fiberVelocity L p y (α v))
    (z : B × V) :
    (inducedJ Q H).J ((atlas K).point L p y) (flatVelocity L p y z) = flatVelocity L p y
      (dolbeaultGraphComplexStructure (fun v => -coeff01 (α v) (α (Complex.I • v))) z) := by
  obtain ⟨v,w⟩ := z
  exact graph_velocity ((inducedJ Q H).J ((atlas K).point L p y))
    (H.lift ((atlas K).point L p y)) (fiberVelocity L p y) α
    (splitJ_lift Q H ((atlas K).point L p y)) (splitJ_fiberVelocity L p y H) hα v w

namespace MatrixMetric.SmoothReduction

variable {L} {m : MatrixMetric L} (r : m.SmoothReduction)

/-- Reduced horizontal lifts determine the complex structure in flat coordinates. -/
theorem inducedJ_flat (p : PathCover K) (y : L.Y.carrier) (α : B →L[ℝ] V)
    (hα : ∀ v, r.connection.lift ((atlas K).point L p y) v = ((v,0) : B × V) - fiberVelocity L p y (α v))
    (z : B × V) :
    (inducedJ Q r.connection).J ((atlas K).point L p y) (flatVelocity L p y z) = flatVelocity L p y
      (dolbeaultGraphComplexStructure (fun v => -coeff01 (α v) (α (Complex.I • v))) z) :=
  inducedJ_flat_velocity L p y α r.connection hα z

/-- The real Higgs field is the complex-linear part of the displacement. -/
theorem realHiggs_flat (hr : r.Harmonic) (p : PathCover K) (y : L.Y.carrier)
    (α : B →L[ℝ] V)
    (hα : ∀ v, r.connection.lift ((atlas K).point L p y) v = ((v,0) : B × V) - fiberVelocity L p y (α v))
    (v : B) :
    ((realHiggs Q (r.splitting hr).θ).theta ((atlas K).point L p y) v).val =
      flatVelocity L p y (0,coeff10 (α v) (α (Complex.I • v))) := by
  let c := r.splitting hr
  have hd (b : B) : realShift Q c.θ c.θbar ((atlas K).point L p y) b = fiberVelocity L p y (α b) := by
    have he : r.connection.lift ((atlas K).point L p y) b + realShift Q c.θ c.θbar ((atlas K).point L p y) b = (b,0) :=
      (c.split ((atlas K).point L p y) b).trans ((atlas K).horizontal_eq_inl L ((atlas K).point L p y) b)
    rw [hα] at he
    exact add_left_cancel (he.trans (sub_add_cancel _ _).symm)
  rw [realHiggs_from_shift Q r.connection c.θ c.θbar,hd,hd,splitJ_fiberVelocity]
  exact linear_velocity (fiberVelocity L p y) (α v) (α (Complex.I • v))

end MatrixMetric.SmoothReduction
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
