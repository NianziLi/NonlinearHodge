import NonlinearBKNMorphism.Geometry.Correspondence.CoordinateFields
import NonlinearBKNMorphism.Geometry.Products.Pullback

/-!
# Hamiltonian presentations of projectable fields

The geometric input is a family of horizontal coefficients and a
family of real Hamiltonian fields in local coordinates. Their ordinary
real derivatives determine the bracket tests on the chart. The Lie
algebra, faithful action, two type components and comoment on the image
are constructed from these data.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace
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
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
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

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Coordinate hypotheses for one point of the bundle. The spaces k
and ham are real spaces of fields recorded by their coefficients over
all patches. In particular they may be infinite dimensional. -/
structure CoefficientData (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (x : X) (U : Opens (B × F)) (ι : Type j) where
  i : ι
  t : B × F
  mem : t ∈ U
  frame : P.T10 x ≃ₗ[ℂ] F
  differential : RealT B V x ≃ₗ[ℝ] B × F
  vertical : ∀ v, differential (realVertical P x v).val = (0,frame v)
  Γ : B →ₗ[ℝ] (ι → functions U)
  horizontal : ∀ b, differential (H.lift x b) = (b,(Γ b i).val t)
  k : Submodule ℝ (ι → functions U)
  totallyReal : ∀ Z ∈ k, Complex.I • Z ∈ k → Z = 0
  parallel : ∀ b Z, Z ∈ k → bracket b 0 (Γ b) Z ∈ k
  R : B →ₗ[ℝ] k
  theta : ∀ b, frame (θ.field x b) =
    ((R b).val i).val t - Complex.I • ((R (Complex.I • b)).val i).val t
  bar : ∀ b, frame (θbar x (baseBar b)) =
    -((R b).val i).val t - Complex.I • ((R (Complex.I • b)).val i).val t
  ham : Submodule ℝ (ι → functions U)
  inclusion : k ≤ ham
  closed : ∀ Z ∈ k, ∀ W ∈ k, bracket 0 0 Z W ∈ ham
  curvature : ∀ a b, bracket a b (Γ a) (Γ b) ∈ ham
  μ : ham →ₗ[ℝ] ℝ
  equivariant : ∀ Z (hZ : Z ∈ k) W (hW : W ∈ k),
    μ ⟨_,closed Z hZ W hW⟩ =
      g.omegaRel.form x
        (realVertical P x (frame.symm ((Z i).val t)))
        (realVertical P x (frame.symm ((W i).val t)))

namespace CoefficientData

variable (d : CoefficientData g H θ θbar x U ι)

def source : B →ₗ[ℝ] (ι → functions U) := d.k.subtype.comp d.R

def phi : B →ₗ[ℂ] (fields U ι) :=
  (includeVertical U ι).comp (linearPart d.source)

def psi : B →ₗ⋆[ℂ] (fields U ι) :=
  (includeVertical U ι).comp (-antiPart d.source)

omit [Nontrivial F] in
theorem real_lift (b : B) :
    real (plusPart (LocalField.horizontal d.Γ)) (minusPart (LocalField.horizontal d.Γ)) b =
      projectable b 0 (d.Γ b) :=
  sum_parts (LocalField.horizontal d.Γ) b

theorem vertical_coeff (Z : ι → functions U) (j : ι) :
    ((atlas d.i d.mem).patch j).coeff (includeVertical U ι Z) = (Z j).val :=
  atlas_coeff d.i d.mem 0 0 Z j

theorem vertical_symbol (Z : ι → functions U) :
    (atlas d.i d.mem).symbol (includeVertical U ι Z) = 0 := by
  change symbol (projectable 0 0 Z) = _
  rw [symbol_projectable d.i d.mem]
  simp

omit [Nontrivial F] in
private theorem bracket_in (Z : fields U ι) (hZ : Z ∈ embed d.k)
    (W : fields U ι) (hW : W ∈ embed d.k) : ⁅Z,W⁆ ∈ embed d.ham := by
  obtain ⟨A,hA,rfl⟩ := hZ
  obtain ⟨D,hD,rfl⟩ := hW
  change ⁅projectable 0 0 A,projectable 0 0 D⁆ ∈ _
  rw [bracket_lie]
  exact mem_embed.mpr (d.closed A hA D hD)

private theorem equivariant_image (Z : fields U ι) (hZ : Z ∈ embed d.k)
    (W : fields U ι) (hW : W ∈ embed d.k) :
    d.μ (retract d.ham ⟨_,d.bracket_in Z hZ W hW⟩) =
      g.omegaRel.form x
        (realVertical P x (d.frame.symm (((atlas d.i d.mem).patch d.i).coeff Z d.t)))
        (realVertical P x (d.frame.symm (((atlas d.i d.mem).patch d.i).coeff W d.t))) := by
  obtain ⟨A,hA,rfl⟩ := hZ
  obtain ⟨D,hD,rfl⟩ := hW
  have e : ⁅includeVertical U ι A,includeVertical U ι D⁆ =
      includeVertical U ι (bracket 0 0 A D) := bracket_lie 0 0 A D
  have h : retract d.ham ⟨_,d.bracket_in (includeVertical U ι A) (mem_embed.mpr hA)
      (includeVertical U ι D) (mem_embed.mpr hD)⟩ = ⟨_,d.closed A hA D hD⟩ := by
    apply Subtype.ext
    exact (congrArg parts e).trans (parts_projectable 0 0 _)
  change d.μ _ = g.omegaRel.form x
    (realVertical P x (d.frame.symm (((atlas d.i d.mem).patch d.i).coeff (includeVertical U ι A) d.t)))
    (realVertical P x (d.frame.symm (((atlas d.i d.mem).patch d.i).coeff (includeVertical U ι D) d.t)))
  rw [d.vertical_coeff,d.vertical_coeff]
  exact (congrArg d.μ h).trans (d.equivariant A hA D hD)

/-- The representation and all its structural identities are induced
by ordinary functions on the charts. -/
def presentation : Presentation g H θ θbar x F (fields U ι) (functions U) ι where
  atlas := atlas d.i d.mem
  index := d.i
  point := d.t
  mem := d.mem
  frame := d.frame
  differential := d.differential
  vertical := d.vertical
  A := plusPart (LocalField.horizontal d.Γ)
  D := minusPart (LocalField.horizontal d.Γ)
  first := symbol_plus d.Γ d.i d.mem
  second := symbol_minus d.Γ d.i d.mem
  horizontal b := by rw [d.real_lift,atlas_coeff]; exact d.horizontal b
  k := embed d.k
  totallyReal Z hZ hI := by
    obtain ⟨W,hW,rfl⟩ := hZ
    change Complex.I • includeVertical U ι W ∈ _ at hI
    rw [← map_smul,mem_embed] at hI
    change includeVertical U ι W = 0
    rw [d.totallyReal W hW hI,map_zero]
  parallel b Z hZ := by
    obtain ⟨W,hW,rfl⟩ := hZ
    rw [d.real_lift]
    change ⁅projectable b 0 (d.Γ b),projectable 0 0 W⁆ ∈ _
    rw [bracket_lie,mem_embed]
    exact d.parallel b W hW
  U := (embedMap d.k).comp d.R
  phi := d.phi
  psi := d.psi
  adapted b := by
    change includeVertical U ι (d.source b - Complex.I • d.source (Complex.I • b)) =
      includeVertical U ι (d.source b) + Complex.I • (-includeVertical U ι (d.source (Complex.I • b)))
    rw [map_sub,map_smul,sub_eq_add_neg,smul_neg]
  conjugate b := by
    change includeVertical U ι (-(d.source b + Complex.I • d.source (Complex.I • b))) =
      -(includeVertical U ι (d.source b)) + Complex.I • (-includeVertical U ι (d.source (Complex.I • b)))
    rw [map_neg,map_add,map_smul,smul_neg,neg_add]
  symbol_phi b := d.vertical_symbol _
  symbol_psi b := d.vertical_symbol _
  higgs b := by
    change _ = ((atlas d.i d.mem).patch d.i).coeff (includeVertical U ι (linearPart d.source b)) d.t
    rw [d.vertical_coeff]
    exact d.theta b
  bar b := by
    change _ = ((atlas d.i d.mem).patch d.i).coeff (includeVertical U ι (-antiPart d.source b)) d.t
    rw [d.vertical_coeff,d.bar]
    change -((d.R b).val d.i).val d.t - Complex.I • ((d.R (Complex.I • b)).val d.i).val d.t =
      -(((d.R b).val d.i).val d.t + Complex.I • ((d.R (Complex.I • b)).val d.i).val d.t)
    abel
  ham := embed d.ham
  inclusion := Submodule.map_mono d.inclusion
  closed := d.bracket_in
  curvature a b := by
    rw [d.real_lift,d.real_lift,bracket_lie,mem_embed]
    exact d.curvature a b
  comoment := d.μ.comp (retract d.ham)
  equivariant := d.equivariant_image

/-- Evaluation of a local coefficient which is real-linear in the base
direction. No topology on the space of all coefficients is needed. -/
def contract (i : ι) (t : B × F) (A : B →ₗ[ℝ] (ι → functions U)) : B →L[ℝ] F :=
  LinearMap.toContinuousLinearMap {
    toFun a := (A a i).val t
    map_add' a b := by rw [map_add]; rfl
    map_smul' r a := by rw [map_smul]; rfl }

private theorem real_scalar {T : Type*} [AddCommGroup T] [Module ℂ T] [Module ℝ T]
    [IsScalarTower ℝ ℂ T] (r : ℝ) (u : T) : r • u = (r : ℂ) • u := by
  simpa using (smul_assoc r (1 : ℂ) u).symm

def antiReal (A : B →ₗ⋆[ℂ] (ι → functions U)) : B →ₗ[ℝ] (ι → functions U) where
  toFun := A
  map_add' := map_add _
  map_smul' r v := by
    change A (r • v) = r • A v
    rw [real_scalar r v,map_smulₛₗ,Complex.conj_ofReal,real_scalar r (A v)]

/-- The total connection and the two Higgs coefficients on each patch. -/
def coefficients (i : ι) : Products.Coefficients B F where
  total p t := if p then
      contract i t ((plusPart d.Γ + linearPart d.source).restrictScalars ℝ)
    else contract i t (antiReal (minusPart d.Γ + (-antiPart d.source)))
  dbar t := contract i t (antiReal (minusPart d.Γ))
  theta t := contract i t ((linearPart d.source).restrictScalars ℝ)

theorem coeff_A (a : B) (i : ι) :
    (d.presentation.atlas.patch i).coeff (d.presentation.A a) =
      (plusPart d.Γ a i).val := by
  change ((atlas d.i d.mem).patch i).coeff (plusPart (LocalField.horizontal d.Γ) a) = _
  rw [horizontal_plus,atlas_coeff]

theorem coeff_D (a : B) (i : ι) :
    (d.presentation.atlas.patch i).coeff (d.presentation.D a) =
      (minusPart d.Γ a i).val := by
  change ((atlas d.i d.mem).patch i).coeff (minusPart (LocalField.horizontal d.Γ) a) = _
  rw [horizontal_minus,atlas_coeff]

theorem coeff_phi (a : B) (i : ι) :
    (d.presentation.atlas.patch i).coeff (d.presentation.phi a) =
      (linearPart d.source a i).val := d.vertical_coeff _ i

theorem coeff_psi (a : B) (i : ι) :
    (d.presentation.atlas.patch i).coeff (d.presentation.psi a) =
      ((-antiPart d.source) a i).val := d.vertical_coeff _ i

/-- Vanishing of the usual chart curvature tensors on the open patches
implies both mixed conditions of a Hamiltonian presentation. -/
theorem of_tensors
    (h : ∀ i t, t ∈ U → ∀ a b, (d.coefficients i).tensors t.1 t.2 a b = 0) :
    d.presentation.Flat ∧ d.presentation.Higgs := by
  constructor
  · intro a b i t ht
    rw [d.coeff_A,d.coeff_D,d.coeff_phi,d.coeff_psi]
    have h' := congrArg (fun p : (Bool → Bool → F) × F × F × F => p.1 true false)
      (h i t ht a b)
    exact h'
  · intro a b i t ht
    rw [d.coeff_D,d.coeff_phi]
    exact congrArg (fun p : (Bool → Bool → F) × F × F × F => p.2.2.1) (h i t ht a b)

/-- Every real bracket-comoment evaluation on the generated
presentation is the given evaluation on the actual chart derivative. -/
theorem curvature_value (a b : B) :
    d.presentation.μ ⁅real d.presentation.A d.presentation.D a,
        real d.presentation.A d.presentation.D b⁆ =
      d.μ ⟨_,d.curvature a b⟩ := by
  let z := ⁅real d.presentation.A d.presentation.D a,real d.presentation.A d.presentation.D b⁆
  have he : z = includeVertical U ι (bracket a b (d.Γ a) (d.Γ b)) := by
    change ⁅real (plusPart (LocalField.horizontal d.Γ)) (minusPart (LocalField.horizontal d.Γ)) a,
      real (plusPart (LocalField.horizontal d.Γ)) (minusPart (LocalField.horizontal d.Γ)) b⁆ = _
    rw [d.real_lift,d.real_lift,bracket_lie]
  rw [d.presentation.mu_on _ (d.presentation.curvature a b)]
  apply congrArg d.μ
  apply Subtype.ext
  exact (congrArg parts he).trans (parts_projectable 0 0 _)

end CoefficientData

end NonlinearBKNMorphism.Graphs.Hamiltonian
