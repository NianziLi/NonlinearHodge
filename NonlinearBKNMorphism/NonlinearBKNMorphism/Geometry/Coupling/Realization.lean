import NonlinearBKNMorphism.Geometry.Coupling.Minimal
import NonlinearBKNMorphism.Geometry.Correspondence.Degree
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Minimal coupling, from fiber charts to unitary frames

For a pair of real base vectors take the horizontal block and the value
of the curvature Hamiltonian as functions of the fiber variable. A
closed form and horizontal lifts in local coordinates give local
constancy of their sum. This determines the value of ζ on a connected
fiber. The chosen reference point need not be the section being tested.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open Complex VectorField Set
open scoped Topology

/-- Conversion between the complex mixed component and the curvature
of the real lifts of ∂x, ∂y. -/
theorem bracket_real_lifts {L : Type*} [LieRing L] [LieAlgebra ℂ L] (A B : L) :
    ⁅A + B, I • (A - B)⁆ = diag ⁅A, B⁆ := by
  simp only [diag, lie_smul, lie_sub, add_lie, lie_self, zero_add, add_zero,
    ← lie_skew B A, smul_sub, smul_neg]
  abel

/-- One fiber chart in total coordinates. The base projection π is
constant on the image of the parameterization i. The horizontal fields
lift constant vector fields. The Hamiltonian equation has the sign
dm = -ι_F ω, with F the bracket of these two fields. -/
structure FiberChart (B F T : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup T] [NormedSpace ℝ T] where
  π : T →L[ℝ] B
  W : T → TwoForm T
  H : T → T
  K : T → T
  U : Set T
  pair : HorizontalPair π W H K U
  s : B
  D : Set F
  domain : IsOpen D
  connected : IsConnected D
  i : F → T
  smooth : DifferentiableOn ℝ i D
  inChart : MapsTo i D U
  inFiber : ∀ z ∈ D, π (i z) = s
  m : T → ℝ
  differentiable : DifferentiableOn ℝ m U
  hamiltonian : ∀ x ∈ U, ∀ v, π v = 0 →
    fderiv ℝ m x v = - W x ![lieBracket ℝ H K x, v]

variable {B F T Y : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [TopologicalSpace Y]

theorem FiberChart.correction (c : FiberChart B F T) :
    ∃! Z : ℝ, ∀ z ∈ c.D, pairing c.W c.H c.K (c.i z) = -c.m (c.i z) + Z :=
  c.pair.correction c.domain c.connected c.smooth c.inChart c.inFiber
    c.differentiable c.hamiltonian

/-- Chartwise evaluation of the horizontal block and curvature potential.
Each point has a single chart on a neighborhood, allowing a change of
chart as one moves around the fiber. -/
def Covered (h m : Y → ℝ) (atlas : Y → FiberChart B F T) : Prop :=
  ∀ y : Y, ∀ᶠ y' in 𝓝 y, ∃ z ∈ (atlas y).D,
    h y' = pairing (atlas y).W (atlas y).H (atlas y).K ((atlas y).i z) ∧
    m y' = (atlas y).m ((atlas y).i z)

theorem locally_constant_sum {h m : Y → ℝ} {atlas : Y → FiberChart B F T}
    (cov : Covered h m atlas) : IsLocallyConstant (h + m) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨Z, hZ, _⟩ := (atlas y).correction
  have hz : ∀ᶠ y' in 𝓝 y, (h + m) y' = Z := by
    filter_upwards [cov y] with y' hy'
    obtain ⟨z, hz, hh, hm⟩ := hy'
    rw [Pi.add_apply, hh, hm, hZ z hz]
    ring
  exact hz.mono fun _ h' => h'.trans hz.self_of_nhds.symm

/-- The value of the correction on the chosen pair is independent of the
point in the connected fiber, even when there is no global fiber chart. -/
theorem unique_correction [ConnectedSpace Y] {h m : Y → ℝ}
    {atlas : Y → FiberChart B F T} (cov : Covered h m atlas) :
    ∃! Z : ℝ, ∀ y : Y, h y = -m y + Z := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  refine ⟨(h + m) y₀, ?_, ?_⟩
  · intro y
    rw [← (locally_constant_sum cov).apply_eq_of_preconnectedSpace y y₀, Pi.add_apply]
    ring
  · intro Z hZ
    rw [Pi.add_apply, hZ y₀]
    ring

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]

/-- Values on a fixed fiber and identifications at the image of the
section. The last condition evaluates on the real pair of horizontal
lifts, not on the mixed coefficient used by the Kähler identity. -/
structure FiberEvaluation (d : Direction E L) (R : LiftPair E T)
    (B F Y : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] where
  horizontal : Y → ℝ
  potential : Y → ℝ
  atlas : Y → FiberChart B F T
  covered : Covered horizontal potential atlas
  u : Y
  atSection : horizontal u = R.ω R.V R.W
  comoment : potential u = d.μ ⁅d.A + d.B, I • (d.A - d.B)⁆

namespace FiberEvaluation

variable {d : Direction E L} {R : LiftPair E T} (c : FiberEvaluation d R B F Y)

/-- Evaluate the correction at any reference point of the fiber. -/
def zeta (y : Y) := c.horizontal y + c.potential y

theorem minimal [ConnectedSpace Y] (y : Y) :
    R.ω R.V R.W = -d.μ (diag ⁅d.A,d.B⁆) + c.zeta y := by
  have h := (locally_constant_sum c.covered).apply_eq_of_preconnectedSpace c.u y
  rw [← c.atSection, ← bracket_real_lifts, ← c.comoment, zeta,
    ← Pi.add_apply, ← h, Pi.add_apply]
  ring

theorem harmonic_section [ConnectedSpace Y] (y : Y) (p q : E)
    (preserves : d.Preserves) (flat : d.curvature = 0) (higgs : d.pseudoDouble = 0) :
    ‖p‖^2 + ‖d.ev d.thetaBar‖^2 - (‖q‖^2 + ‖d.ev d.theta‖^2) =
      R.pull p q - c.zeta y :=
  harmonic_identity _ _ _ _ _ _ _ d rfl rfl
    (horizontal_identity p q R.V R.W R.ι R.ω R.alt R.res R.left R.right)
    (c.minimal y) preserves flat higgs

end FiberEvaluation

theorem minimal_in_frame {S : Type*} {n : ℕ} {E L T Y : S → Type*}
    [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    [∀ s, NormedAddCommGroup (T s)] [∀ s, NormedSpace ℝ (T s)]
    [∀ s, TopologicalSpace (Y s)] [∀ s, ConnectedSpace (Y s)]
    {d : (s : S) → Fin n → Direction (E s) (L s)}
    {R : (s : S) → Fin n → LiftPair (E s) (T s)}
    (c : ∀ s i, FiberEvaluation (d s i) (R s i) B F (Y s))
    (ref : ∀ s, Y s) :
    Frame.Minimal d R (fun s i => (c s i).zeta (ref s)) :=
  fun s i => (c s i).minimal (ref s)

end NonlinearBKNMorphism.Coupling
