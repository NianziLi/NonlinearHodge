import NonlinearBKNMorphism.Geometry.HarmonicMetric.FrameAction
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FrameCoefficient

/-!
# The map on the total space of the associated line

A scalar at a point denotes the coefficient in the preferred frame
based at that point. The relation used for the quotient is the diagonal
orbit relation, with the linearization transported from the determinant
action by the chosen model isomorphism.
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

variable {Ω : TwoForm E Y} {hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω}
  {n : ℕ} {M : Bochner.Line.Atlas E Y}
  (e : Bochner.Line.Atlas.FrameIso ((Model.atlas Ω hΩ).tensorPower n) M)

local notation "U" => P.carrier × Y
local notation "V" => T × E

local notation "Z" => P.carrier × Y × ℂ

/-- The action in the centered frames of the polarizing line. -/
def linearization (a : H.carrier) (y : Y) : ℂ :=
  e.u (a • y) (a • y) (a • y) * actionJac E a y ^ n * (e.u y y y)⁻¹

/-- The associated line identifies (p a,y,v) with (p,a y,a v). -/
def Related (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
    (z z' : Z) : Prop :=
  ∃ a : H.carrier, z'.1 = π.act (z.1,a) ∧ z.2.1 = a • z'.2.1 ∧
    z.2.2 = linearization e a z'.2.1 * z'.2.2

def project (z : Z) : X × ℂ :=
  let u := (z.1,z.2.1)
  (Q.q u,coeff Q C e (Q.q u) z.2.1 u * z.2.2)

include base hC hd in
theorem equivariant (j : X) (p : P.carrier) (a : H.carrier) (y : Y)
    (hj : Q.q (p,a • y) ∈ (C.atPoint j).e.source) :
    coeff Q C e j y (π.act (p,a),y) =
      coeff Q C e j (a • y) (p,a • y) * linearization e a y := by
  have h := e.ne (a • y) (a • y) (a • y) (M.center _) (((Model.atlas Ω hΩ).tensorPower n).center _)
  simp only [coeff,linearization,← action_change Q base C hC hd j p a y hj,mul_pow]
  have h' := e.ne y y y (M.center y) (((Model.atlas Ω hΩ).tensorPower n).center y)
  field_simp

variable (his : Isometric Q i base g Ω)

include hd hC his in
theorem coeff_ne (j : X) (k : Y) (u : U)
    (hj : Q.q u ∈ (C.atPoint j).e.source) (hk : u.2 ∈ M.U k) :
    coeff Q C e j k u ≠ 0 := by
  have hp (y : Y) (v : E) (hv : v ≠ 0) : 0 < val Ω y ![v,Complex.I • v] :=
    hΩ.2.2 ⟨y,v⟩ hv
  exact mul_ne_zero (pow_ne_zero _
    (multiplier_ne Q i base C hC hd g his hp j u.1 u.2 hj))
    (inv_ne_zero (e.ne k u.2 u.2 hk (((Model.atlas Ω hΩ).tensorPower n).center _)))

include hd hC his in
theorem project_surjective : Function.Surjective (project Q C e) := by
  rintro ⟨x,v⟩
  obtain ⟨r,y,h⟩ := representative Q i x
  subst x
  let u := (i.inc r,y)
  have h₀ := coeff_ne Q i base C hC hd g e his (Q.q u) y u (C.mem _) (M.center _)
  exact ⟨(i.inc r,y,v / coeff Q C e (Q.q u) y u),Prod.ext rfl
    (mul_div_cancel₀ v h₀)⟩

include hd hC his in
theorem orbit_iff (z z' : Z) :
    project Q C e z = project Q C e z' ↔ Related e π z z' := by
  rcases z with ⟨p,y,v⟩
  rcases z' with ⟨q,w,t⟩
  have h (a : H.carrier) :
      project Q C e (p,a • w,v) = project Q C e (π.act (p,a),w,t) ↔
        v = linearization e a w * t := by
    have hx := C.mem (Q.q (p,a • w))
    have h₀ := coeff_ne Q i base C hC hd g e his _ _ (p,a • w) hx (M.center _)
    simp only [project,← orbit Q p a w,Prod.mk.injEq,true_and]
    rw [equivariant Q base C hC hd e _ _ _ _ hx,mul_assoc]
    exact mul_right_inj' h₀
  constructor
  · intro he
    obtain ⟨a,ha,hb⟩ := (Q.orbits p y q w).mp (congrArg Prod.fst he)
    subst q
    subst y
    exact ⟨a,rfl,rfl,(h a).mp he⟩
  · rintro ⟨a,ha,hb,hv⟩
    change q = π.act (p,a) at ha
    change y = a • w at hb
    change v = linearization e a w * t at hv
    subst q
    subst y
    exact (h a).mpr hv

end LineQuotient
end NonlinearBKNMorphism.Polarized.Principal

