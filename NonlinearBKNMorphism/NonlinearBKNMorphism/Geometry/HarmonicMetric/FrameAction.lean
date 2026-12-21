import NonlinearBKNMorphism.Geometry.HarmonicMetric.FrameJacobian

/-!
# Equivariance of the induced vertical determinant

Right multiplication of the principal frame contributes exactly
the determinant of the differential of the model group action.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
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

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections
open private secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


namespace LineQuotient
open Graphs.Hamiltonian

open private smooth_action from NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionScalar

def actionDerivative (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [ChartedSpace E Y] (a : H.carrier) (y : Y) : E →L[ℂ] E :=
  mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (fun z : Y => a • z) y

def actionJac (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [ChartedSpace E Y] (a : H.carrier) (y : Y) : ℂ :=
  LinearMap.det (actionDerivative E a y).toLinearMap

omit [FiniteDimensional ℝ E] [T2Space X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℝ, S.model × E) ∞ X]
    [IsManifold 𝓘(ℂ, S.model × E) 1 X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [IsManifold 𝓘(ℂ, E) 1 Y] in
include Q in
theorem actionJac_ne (a : H.carrier) (y : Y) :
    actionJac E a y ≠ 0 := by
  let f := fun z : Y => a • z
  let r := fun z : Y => a⁻¹ • z
  have hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f y := (secondAxis (Q.actionHol (a,y))).1
  have hr : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) r (f y) :=
    (secondAxis (Q.actionHol (a⁻¹,f y))).1
  have h := mfderiv_comp y hr hf
  rw [show r ∘ f = id by funext z; exact inv_smul_smul a z,mfderiv_id] at h
  apply RicciGenerator.det_ne_zero
  exact Function.LeftInverse.injective (g := (show E →L[ℂ] E from
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) r (f y))) (fun v => (DFunLike.congr_fun h v).symm)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℝ, S.model × E) ∞ X]
    [IsManifold 𝓘(ℂ, S.model × E) 1 X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [IsManifold 𝓘(ℂ, E) 1 Y] in
theorem orbit (p : P.carrier) (a : H.carrier) (y : Y) :
    Q.q (p,a • y) = Q.q (π.act (p,a),y) :=
  (Q.orbits _ _ _ _).mpr ⟨a,rfl,rfl⟩

include base hd hC in
theorem action_change (j : X) (p : P.carrier) (a : H.carrier) (y : Y)
    (hj : Q.q (p,a • y) ∈ (C.atPoint j).e.source) :
    multiplier Q C j p (a • y) * actionJac E a y = multiplier Q C j (π.act (p,a)) y := by
  let f := fun z : Y => a • z
  let c := fun z : Y => Q.q (p,z)
  let b := fun z : Y => Q.q (π.act (p,a),z)
  have he : c ∘ f = b := funext (orbit Q p a)
  have hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) f y :=
    (secondAxis (((smooth_action Q) (a,y)).mdifferentiableAt (by simp))).1
  have hh : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f y := (secondAxis (Q.actionHol (a,y))).1
  have hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,A) c (f y) :=
    (secondAxis ((Q.smoothQ (p,f y)).mdifferentiableAt (by simp))).1
  have h := mfderiv_comp y hc hf
  rw [he] at h
  have hdv (v : E) : D E A c (f y) (actionDerivative E a y v) = D E A b y v := by
    have h' : D E E f y v = actionDerivative E a y v := underlyingDerivative hh v
    rw [← h']
    exact (DFunLike.congr_fun h v).symm
  have hk : Q.q (π.act (p,a),y) ∈ (C.atPoint j).e.source := by
    rw [← orbit Q p a y]
    exact hj
  have eq (x x' : X) (hx : x ∈ (C.atPoint j).e.source) (hx' : x' ∈ (C.atPoint j).e.source)
      (u : verticalSpace B E F.f x) (v : verticalSpace B E F.f x')
      (hxx : x = x') (hu : (show A from u.val) = (show A from v.val)) :
      (C.product hC j).frame hx (graph10 F _ u) =
        (C.product hC j).frame hx' (graph10 F _ v) := by
    subst x'
    rw [Subtype.ext hu]
  rw [multiplier,multiplier,actionJac,← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext
  intro v
  change centered Q C j p (a • y) (actionDerivative E a y v) = centered Q C j (π.act (p,a)) y v
  rw [centered_frame Q base C hC hd j p _ hj,centered_frame Q base C hC hd j _ _ hk]
  exact eq _ _ hj hk _ _ (orbit Q p a y) (hdv v)

variable {Ω : TwoForm E Y} (hΩ : Isometric Q i base g Ω)
  (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])

include hd hC hp hΩ in
theorem multiplier_ne (j : X) (p : P.carrier) (y : Y)
    (hx : Q.q (p,y) ∈ (C.atPoint j).e.source) :
    multiplier Q C j p y ≠ 0 := by
  obtain ⟨r,z,hz⟩ := representative Q i (Q.q (p,y))
  obtain ⟨a,ha,hz'⟩ := (Q.orbits _ _ _ _).mp hz
  subst z
  subst p
  have hj : Q.q (i.inc r,a • y) ∈ (C.atPoint j).e.source := by rw [hz]; exact hx
  rw [← action_change Q base C hC hd j _ a y hj]
  exact mul_ne_zero (det_nonzero Q i base C hC hd g j (a • y) hΩ hp r hj)
    (actionJac_ne Q a y)

end LineQuotient
end NonlinearBKNMorphism.Polarized.Principal

