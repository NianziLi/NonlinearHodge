import NonlinearBKNMorphism.Geometry.Coupling.AssociatedGlobal
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# The associated forms in the graph correspondence

The reduction supplies a closed form on each original bundle. Use its
fiber metric in the section and graph formulas. A lift of the local
Hamiltonian generators is needed only up to the ineffective ideal.
The numerical comoment, the bracket identity and the zero correction are
derived from the action and the two curvature realizations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

namespace Hamiltonian.ReductionFrames
open Coupling.Global Coupling.Associated Coupling.Associated.HamiltonianAction

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {G K P₀ Q₀ Z : Type*} [Group K] [Group G] [MulAction K P₀] [MulAction G Q₀]
    [MulAction K Y] [MulAction G Y] [TopologicalSpace K]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [ContinuousSMul K Y] [FiniteDimensional ℝ Z]
    {T : Coupling.Associated.Bundle K Z Y V G P₀ Q₀ S X (B × V) B}
    (c : Chart.Cover T)

/-- Identifications of projection, connection and fiber metric with
the ones in the bundle used for the graph construction. -/
structure Realizes (c : Chart.Cover T) (g : FiberwiseKahlerMetric P)
    (H : RealConnection B V P.f) : Prop where
  projection : T.f = P.f
  connection : ∀ x b, T.lift x b = H.lift x b
  metric : ∀ x (v w : verticalSpace B V P.f x), g.omegaRel.form x v w =
    T.M.form ((c.atPoint x).fiber x)
      (Global.D (B × V) V (c.atPoint x).fiber x v.val)
      (Global.D (B × V) V (c.atPoint x).fiber x w.val)

variable (h : Realizes c g H)

include h in
theorem induces : Bochner.Induces g H (fun x => bilinear (Global.val c.form x)) where
  alternating x := bilinear_isAlt (Global.val c.form x)
  restricts x v w := by
    change Global.val c.form x ![v.val,w.val] = _
    rw [h.metric]
    exact c.vertical (c.atPoint x) (c.mem x) _ _
      (by rw [h.projection]; exact v.property) (by rw [h.projection]; exact w.property)
  orthogonal x a v := by
    change Global.val c.form x ![H.lift x a,v.val] = _
    exact (congrArg (fun t : B × V => Global.val c.form x ![t,v.val])
      (h.connection x a).symm).trans
      (c.orthogonal x a _ (by rw [h.projection]; exact v.property))

/-- Projectable fields in the local analytic presentation, before a
comoment is chosen. The lifts only have to preserve the Lie bracket
and curvature as vector fields on the reference fiber. -/
structure Generators (c : Chart.Cover T) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (x : X) (F : Type u) (L E ι : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
    [AddCommGroup E] [Module ℂ E] where
  atlas : FieldAtlas B F L E ι
  index : ι
  point : B × F
  mem : point ∈ (atlas.patch index).domain
  frame : P.T10 x ≃ₗ[ℂ] F
  differential : RealT B V x ≃ₗ[ℝ] B × F
  vertical : ∀ v, differential (realVertical P x v).val = (0,frame v)
  A : B →ₗ[ℂ] L
  D : B →ₗ⋆[ℂ] L
  first : ∀ b, atlas.symbol (A b) = (b,0)
  second : ∀ b, atlas.symbol (D b) = (0,b)
  horizontal : ∀ b, differential (H.lift x b) =
    (b,(atlas.patch index).coeff (real A D b) point)
  k : Submodule ℝ L
  totallyReal : ∀ z ∈ k, Complex.I • z ∈ k → z = 0
  parallel : ∀ b z, z ∈ k → ⁅real A D b,z⁆ ∈ k
  U : B →ₗ[ℝ] k
  phi : B →ₗ[ℂ] L
  psi : B →ₗ⋆[ℂ] L
  adapted : ∀ b, phi b = (U b).val + Complex.I • (-(U (Complex.I • b)).val)
  conjugate : ∀ b, psi b = -(U b).val + Complex.I • (-(U (Complex.I • b)).val)
  symbol_phi : ∀ b, atlas.symbol (phi b) = 0
  symbol_psi : ∀ b, atlas.symbol (psi b) = 0
  higgs : ∀ b, frame (θ.field x b) = (atlas.patch index).coeff (phi b) point
  bar : ∀ b, frame (θbar x (baseBar b)) = (atlas.patch index).coeff (psi b) point
  ham : Submodule ℝ L
  inclusion : k ≤ ham
  closed : ∀ p ∈ k, ∀ q ∈ k, ⁅p,q⁆ ∈ ham
  curvature : ∀ a b, ⁅real A D a, real A D b⁆ ∈ ham
  generator : ham →ₗ[ℝ] Z
  represents : ∀ p (hp : p ∈ k),
    Global.D (B × V) V (c.atPoint x).fiber x
      (realVertical P x (frame.symm ((atlas.patch index).coeff p point))).val =
    fundamental K Z V ((c.atPoint x).fiber x) (generator ⟨p,inclusion hp⟩)
  bracket : ∀ p (hp : p ∈ k) q (hq : q ∈ k),
    action K Z Y V (generator ⟨⁅p,q⁆,closed p hp q hq⟩) =
      action K Z Y V (commutator K (generator ⟨p,inclusion hp⟩) (generator ⟨q,inclusion hq⟩))
  principal : ∀ a b, action K Z Y V (generator ⟨⁅real A D a,real A D b⁆,curvature a b⟩) =
    fields K P₀ Z Y V (T.curv a b) ((c.atPoint x).r (T.f x))

variable (ho : ∀ y : Y, MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,V) (fun k : K => k⁻¹ • y) 1)
    (ha : ∀ a : Z, MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,Z) (fun k : K => adjoint Z k a) 1)

section Point
variable {L E ι : Type*} [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
    [AddCommGroup E] [Module ℂ E] {x : X} (d : Generators c H θ θbar x F L E ι)

omit [FiniteDimensional ℝ V] [T2Space Y] [SecondCountableTopology Y] in
/-- A generator differing by a vector field in the action kernel
defines the same comoment. -/
theorem moment_congr (M : HamiltonianAction K Z Y V) (o : Y) {a b : Z} (z : Y)
    (he : action K Z Y V a = action K Z Y V b) :
    (M.normalized o).μ z a = (M.normalized o).μ z b := by
  have h : (action K Z Y V).rangeRestrict a = (action K Z Y V).rangeRestrict b := Subtype.ext he
  rw [← M.effective_apply, ← M.effective_apply, h]

/-- Apply the normalized covector to a lift. Its infinitesimal
equivariance follows from differentiating the K-action. -/
def presentation (h : Realizes c g H)
    (ho : ∀ y : Y, MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,V) (fun k : K => k⁻¹ • y) 1)
    (ha : ∀ a : Z, MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,Z) (fun k : K => adjoint Z k a) 1)
    (d : Generators c H θ θbar x F L E ι) :
    Presentation g H θ θbar x F L E ι where
  atlas := d.atlas
  index := d.index
  point := d.point
  mem := d.mem
  frame := d.frame
  differential := d.differential
  vertical := d.vertical
  A := d.A
  D := d.D
  first := d.first
  second := d.second
  horizontal := d.horizontal
  k := d.k
  totallyReal := d.totallyReal
  parallel := d.parallel
  U := d.U
  phi := d.phi
  psi := d.psi
  adapted := d.adapted
  conjugate := d.conjugate
  symbol_phi := d.symbol_phi
  symbol_psi := d.symbol_psi
  higgs := d.higgs
  bar := d.bar
  ham := d.ham
  inclusion := d.inclusion
  closed := d.closed
  curvature := d.curvature
  comoment := ((T.M.normalized T.o).μ ((c.atPoint x).fiber x)).toLinearMap.comp d.generator
  equivariant p hp q hq := by
    rw [h.metric, d.represents p hp, d.represents q hq]
    exact (moment_congr T.M T.o _ (d.bracket p hp q hq)).trans
      ((T.M.normalized T.o).bracket _ _ _ (ho _) (ha _))

end Point

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℝ B]
    (d : (x : X) → Generators c H θ θbar x F (L x) E ι)

/-- The numerical realization of the principal curvature agrees with
the potential of the real lifts in the field presentation. -/
theorem realPotential_eq (x : X) (a b : B) :
    realPotential (fun x => presentation c h ho ha (d x)) x ![a,b] =
      T.M.comoment T.R T.o ((fields K P₀ Z Y V).rangeRestrict (T.curv a b)) (T.q x) := by
  let i := c.atPoint x
  rw [i.represents x (c.mem x), T.M.comoment_apply]
  exact ((presentation c h ho ha (d x)).curvature_comoment a b).trans
    (moment_congr T.M T.o (i.fiber x) (b := (T.curv a b).val (i.r (T.f x)))
      ((d x).principal a b))

/-- The assembled form has zero correction in the same convention
as the correspondence theorem. -/
theorem corrected :
    Corrected (fun x => presentation c h ho ha (d x)) c.form 0 := by
  intro x a b
  have h₁ : Global.val c.form x ![H.lift x a,H.lift x b] =
      Global.val c.form x ![T.lift x a,T.lift x b] := by
    rw [h.connection, h.connection]
  refine (congrArg₂ (· + ·) h₁ (realPotential_eq c h ho ha d x a b)).trans ?_
  rw [c.horizontal, neg_add_cancel]
  rfl

open SmoothMorphism

/-- The data for one factor of the graph calculation, using the form
constructed from the associated bundle. The two curvature tests are
still imposed on local fields. -/
def factorData (hs : SmoothConjugateField P θbar)
    (m : (x : X) → Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (hf : ∀ x, (presentation c h ho ha (d x)).Flat)
    (hg : ∀ x, (presentation c h ho ha (d x)).Higgs) :
    FactorData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (fiberHermitian P g) m (fun x => bilinear (Global.val c.form x)) 0 L := by
  have z : (fun s => bilinear (Global.val (0 : Subfibrations.TwoForm B S) s)) =
      (0 : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) := by
    funext s
    ext a b
    rfl
  rw [← z]
  exact factors (fun x => presentation c h ho ha (d x)) hs c.form 0
    (corrected c h ho ha d) m (induces c h) hf hg

end Hamiltonian.ReductionFrames
end NonlinearBKNMorphism.Graphs
