import NonlinearBKNMorphism.Geometry.HarmonicMetric.FrameOrbits

/-!
# The associated line as the orbit quotient

The isomorphism is holomorphic and linear in the pullback frames.
The induced equivalence on the quotient takes its values in the
preferred coordinates of the total determinant line.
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

attribute [local instance] productCharts productComplex

open private secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℝ, S.model × E) ∞ X]
    [IsManifold 𝓘(ℂ, S.model × E) 1 X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [IsManifold 𝓘(ℂ, E) 1 Y] in
include Q in
private theorem actionJac_mul (a b : H.carrier) (y : Y) :
    actionJac E (a*b) y = actionJac E a (b • y) * actionJac E b y := by
  let f := fun z : Y => a • z
  let h := fun z : Y => b • z
  have hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f (h y) :=
    (secondAxis (Q.actionHol (a,h y))).1
  have hh : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) h y := (secondAxis (Q.actionHol (b,y))).1
  have hv := mfderiv_comp y hf hh
  rw [show f ∘ h = fun z : Y => (a*b) • z from funext fun z => (mul_smul a b z).symm] at hv
  unfold actionJac
  rw [← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun v => DFunLike.congr_fun hv v

omit [FiniteDimensional ℝ E] [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] in
theorem linearization_one (y : Y) : linearization e (1 : H.carrier) y = 1 := by
  have hj : actionJac E (1 : H.carrier) y = 1 := by
    have h : (actionDerivative E (1 : H.carrier) y).toLinearMap = LinearMap.id := by
      unfold actionDerivative
      rw [show (fun z : Y => (1 : H.carrier) • z) = id from funext (one_smul H.carrier),mfderiv_id]
      rfl
    rw [actionJac,h,LinearMap.det_id]
  rw [linearization,hj,one_pow,mul_one,one_smul,mul_inv_cancel₀
    (e.ne y y y (M.center y) (mem_chart_source E y))]

omit [FiniteDimensional ℝ E] [T2Space X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℝ, S.model × E) ∞ X]
    [IsManifold 𝓘(ℂ, S.model × E) 1 X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] in
include Q in
theorem linearization_mul (a b : H.carrier) (y : Y) :
    linearization e (a*b) y = linearization e a (b • y) * linearization e b y := by
  have h := e.ne (b • y) (b • y) (b • y) (M.center _) (mem_chart_source E _)
  have h' := e.ne y y y (M.center y) (mem_chart_source E y)
  unfold linearization
  rw [actionJac_mul Q,mul_smul,mul_pow]
  field_simp

omit [FiniteDimensional ℝ E] [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] in
/-- Any given linearization making the model isomorphism equivariant
must agree with the one used in the orbit relation. -/
theorem linearization_unique (r : H.carrier → Y → ℂ)
    (hr : ∀ a y, r a y * e.u y y y =
      e.u (a • y) (a • y) (a • y) * actionJac E a y ^ n) :
    r = linearization e := by
  funext a y
  rw [linearization,← hr,mul_inv_cancel_right₀ (e.ne y y y (M.center _) (mem_chart_source E _))]

/-- The associated polarization in a line atlas N. The quotient is
described by its actual diagonal orbits. On the product of the
principal space and the fiber, the induced map is a holomorphic
isomorphism of pullbacks and its local coefficients agree with
the map on the quotient. -/
def Associated (N : Bochner.Line.Atlas (S.model × E) X) : Prop :=
  ∃ τ : Setoid Z, (∀ z z', τ.r z z' ↔ Related e π z z') ∧
    ∃ (φ : Quotient τ ≃ X × ℂ)
      (ψ : Bochner.Line.Atlas.FrameIso
        (Bochner.Line.Atlas.pullback Prod.snd (snd_hol (P := P) (E := E) (Y := Y)) M)
        (Bochner.Line.Atlas.pullback Q.q (quotient_hol Q) N)),
      ∀ p y z, φ (Quotient.mk τ (p,y,z)) = (Q.q (p,y),ψ.u (p,y) (p,y) (p,y) * z)

variable (his : Isometric Q i base g Ω)
  (N : Bochner.Line.Atlas (S.model × E) X)
  (hU : N.U = (fun x => (C.atPoint x).e.source))
  (hg : ∀ j k x, N.g j k x = jacobian C j k x ^ n)

include his hd hC hU hg in
theorem associated : Associated Q e N := by
  have ht (z : U) (j : U) (hj : Q.q z ∈ N.U (Q.q j)) :
      Q.q z ∈ (C.atPoint (Q.q j)).e.source := by rwa [hU] at hj
  let ψ : Bochner.Line.Atlas.FrameIso
      (Bochner.Line.Atlas.pullback Prod.snd (snd_hol (P := P) (E := E) (Y := Y)) M)
      (Bochner.Line.Atlas.pullback Q.q (quotient_hol Q) N) := {
    u := fun j k z => coeff Q C e (Q.q j) k.2 z
    regular := fun j k z hj hk =>
      coeff_regular Q base C hC hd e _ _ z.1 z.2 (ht z j hj) hk
    ne := fun j k z hj hk => coeff_ne Q i base C hC hd g e his _ _ z (ht z j hj) hk
    left := by
      intro j k l z hj hk _
      change N.g (Q.q j) (Q.q k) (Q.q z) * _ = _
      rw [hg]
      exact change_target Q base C hC hd e _ _ _ _ (ht z j hj) (ht z k hk)
    right := fun _ _ _ _ _ hk hl => change_source Q C e _ _ _ _ hk hl }
  let τ : Setoid Z := Setoid.ker (project Q C e)
  let f : Quotient τ → X × ℂ := Quotient.lift (project Q C e) (fun _ _ h => h)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      exact fun _ _ h => Quotient.sound h
    · intro x
      obtain ⟨z,hz⟩ := project_surjective Q i base C hC hd g e his x
      exact ⟨Quotient.mk τ z,hz⟩
  exact ⟨τ,orbit_iff Q i base C hC hd g e his,Equiv.ofBijective f hf,ψ,fun _ _ _ => rfl⟩

end LineQuotient
end NonlinearBKNMorphism.Polarized.Principal

