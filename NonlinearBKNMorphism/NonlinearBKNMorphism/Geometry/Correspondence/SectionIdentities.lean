import NonlinearBKNMorphism.Geometry.Correspondence.SectionAlpha
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators

/-!
# The two curvature identities for arbitrary sections

The curvature and both pseudocurvatures are retained. The second
right-hand side contains the actual exterior derivative of the
pulled-back comoment. The frame may be selected at the point in
question, independently of every other point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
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
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner MeasureTheory

local instance identityRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance identityReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
open SmoothMorphism Transgression Filter

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E J : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (J x))
    (u : SmoothSection B V P.f)
    {m : FiberComoment B V P.f}
    (ρ : FiberAction c m)
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "V₀" => (fun s => verticalModel g (u.map s))
local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))
local notation "δ₀" => (fun s r => BundleDirection.inModel (Presentation.direction (c (u.map s)) r) (verticalModel g (u.map s)))

variable (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B)

local notation "C₀" => sectionComponents P u A D θ θbar fr e₀

/-- Both realified mixed terms lie in the initial Hamiltonian domain.
The value of any extension of the comoment away from that subspace
is immaterial. -/
theorem curvature_terms_mem (s : S) (r : B) :
    let d := δ₀ s r
    diag (d.curvature - d.pseudoPrime - d.pseudoDouble) ∈ (c (u.map s)).ham ∧
    diag (d.pseudoPrime - d.pseudoDouble) ∈ (c (u.map s)).ham := by
  let a := c (u.map s)
  let d := δ₀ s r
  have hr : Complex.I • (d.A - d.B) = real a.A a.D (Complex.I • r) :=
    (real_rotated _ _ _).symm
  have hh : diag ⁅d.A,d.B⁆ ∈ a.ham := by
    rw [← bracket_real_lifts,hr]
    exact a.curvature r (Complex.I • r)
  have hx : d.X ∈ a.k := d.x_mem
  have hy : d.Y ∈ a.k := d.y_mem
  have hk := a.closed _ hx _ hy
  constructor
  · have he : d.curvature - d.pseudoPrime - d.pseudoDouble =
        ⁅d.A,d.B⁆ + ⁅d.theta,d.thetaBar⁆ := by rw [d.curvature_decomposition]; abel
    change diag (d.curvature - d.pseudoPrime - d.pseudoDouble) ∈ a.ham
    rw [he,diag_add,Direction.theta,Direction.thetaBar,diag_theta_bracket]
    exact a.ham.add_mem hh (a.ham.add_mem (a.ham.add_mem hk hk) (a.ham.add_mem hk hk))
  · change diag (d.pseudoPrime - d.pseudoDouble) ∈ a.ham
    rw [← d.dhK_eq,Direction.dhK,hr]
    exact a.inclusion (a.k.sub_mem (a.parallel r _ (a.k.add_mem hy hy))
      (a.parallel _ _ (a.k.neg_mem (a.k.add_mem hx hx))))

theorem direction_components (s : S) (i : Fin n) :
    (C₀ s i).t = (δ₀ s (fr s i)).ev (δ₀ s (fr s i)).theta ∧
    (C₀ s i).b = (δ₀ s (fr s i)).ev (δ₀ s (fr s i)).thetaBar := by
  let x := u.map s
  let b := fr s i
  have ht := (c x).field b
  have hb := (c x).conjugate_field b
  rw [(c x).adapted b] at ht
  rw [(c x).conjugate b] at hb
  exact ⟨congrArg (fiberCoordinates (verticalModel g x)) ht,
    congrArg (fiberCoordinates (verticalModel g x)) hb⟩

variable {ζ : Subfibrations.TwoForm B S} (corr : Corrected c Ω ζ)

include corr ind hA hD in
theorem prime_curvature (s : S) :
    Frame.prime C₀ s - Frame.doublePrime C₀ s =
      contraction (fr s) (sectionForm u (fun x => bilinear (Global.val Ω x)) s) +
      (∑ i, let d := δ₀ s (fr s i)
            d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble))) -
        contraction (fr s) (fun a b => Global.val ζ s ![a,b]) := by
  let W := fun x => bilinear (Global.val Ω x)
  have aux (i : Fin n) :
      (C₀ s i).prime - (C₀ s i).doublePrime =
        (verticalNormSq g (u.map s) (partialOp P u A s (fr s i)) -
          verticalNormSq g (u.map s) (dbar P u D s (baseBar (fr s i)))) +
        horizontalForm u H W s (fr s i) (Complex.I • fr s i) +
        (let d := δ₀ s (fr s i)
         d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble))) -
        Global.val ζ s ![fr s i,Complex.I • fr s i] := by
    let d := δ₀ s (fr s i)
    let b := fr s i
    let v := C₀ s i
    let l := horizontalForm u H W s b (Complex.I • b)
    let r := Global.val ζ s ![b,Complex.I • b]
    have hm : l = -d.μ (diag ⁅d.A,d.B⁆) + r := by
      have h := corr (u.map s) b (Complex.I • b)
      rw [realPotential, potential_diag, u.right] at h
      exact eq_neg_add_iff_add_eq.mpr ((add_comm _ _).trans h)
    obtain ⟨ht,hb⟩ := direction_components c u A D fr s i
    have e := kahler_identity v.p v.q v.t v.b (‖v.p‖ ^ 2 - ‖v.q‖ ^ 2 + l)
      l r d ht hb (by ring) hm
    have hp : ‖v.p‖ ^ 2 = verticalNormSq g (u.map s) (partialOp P u A s b) :=
      fiberCoordinates_norm (V₀ s) _
    have hq : ‖v.q‖ ^ 2 = verticalNormSq g (u.map s) (dbar P u D s (baseBar b)) :=
      fiberCoordinates_norm (V₀ s) _
    exact e.trans (by rw [hp,hq])
  have h := nonlinearBKN g u H W A D hA hD ind s (fr s)
  rw [contraction_sub] at h
  unfold Frame.prime Frame.doublePrime
  rw [← Finset.sum_sub_distrib]
  simp_rw [aux]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  change partialOpSq g u A (fr s) s - dbarOpSq g u D (fr s) s +
    contraction (fr s) (horizontalForm u H W s) + _ - _ = _
  rw [h,sub_add_cancel]
  rfl

include ρ hs law par ind hA hD in
theorem conjugate_curvature (s : S) :
    Frame.conjugate C₀ s - Frame.energy C₀ s =
      -2 * contraction (fr s) (fun a b =>
        Global.val (derivativeOne (sectionAlpha c u)) s ![a,b]) +
      2 * (∑ i, let d := δ₀ s (fr s i)
               d.μ (diag (d.pseudoPrime - d.pseudoDouble))) := by
  unfold Frame.conjugate Frame.energy contraction
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let d := δ₀ s (fr s i)
  let v := C₀ s i
  have he : v = d.coefficients v.p v.q := by
    obtain ⟨ht,hb⟩ := direction_components c u A D fr s i
    change v = ⟨v.p,v.q,d.ev d.theta,d.ev d.thetaBar⟩
    rw [← ht,← hb]
  have h := sectionAlpha_exterior c u ρ hs law par ind A D hA hD fr s i
  dsimp only at h ⊢
  rw [h]
  exact (congrArg (fun y => y.conjugateEnergy - y.energy) he).trans (d.dc_identity v.p v.q)

end NonlinearBKNMorphism.Graphs.Hamiltonian
