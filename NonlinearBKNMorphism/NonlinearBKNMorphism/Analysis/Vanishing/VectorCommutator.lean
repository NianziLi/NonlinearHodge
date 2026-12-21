import NonlinearBKNMorphism.Analysis.Vanishing.VectorBKN

/-!
# The Lefschetz commutators on sections

Only degrees zero through three are involved. A degree-one output of
fixed type is stored by its values on the complex frame. Higher inputs
are evaluated on arbitrary real directions. The blocks present below
are precisely those reached from a section by one multiplication and
one contraction. No identity on higher-degree inputs is asserted.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Complex ChernLu Bochner
open scoped Manifold

namespace ZeroForm

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}

abbrev Blocks (E W : Type*) [NormedAddCommGroup W] (n : ℕ) :=
  W × Columns (Fin n) W × (E → E → W) × (E → E → E → W)

def sectionValue (a : W) : Blocks E W n := (a,0,0,0)

/-- The 2→0 and 3→1 components of the Lefschetz contraction. -/
def contract (e : Module.Basis (Fin n) ℂ E) (b : Blocks E W n) : Blocks E W n :=
  (∑ j, b.2.2.1 (e j) (I • e j),
    WithLp.toLp 2 (fun i => ∑ j, b.2.2.2 (e i) (e j) (I • e j)),0,0)

/-- Degree-zero component of multiplication by iF. -/
def curvatureWedge (A : OneForm E W) (x : E) (b : Blocks E W n) : Blocks E W n :=
  (0,0,fun v w => I • curvature A x v w b.1,0)

/-- Degree-zero component of multiplication by the given three-form. -/
def threeWedge (H : E → E → E → ℂ) (b : Blocks E W n) : Blocks E W n :=
  (0,0,0,fun v w z => H v w z • b.1)

/-- For contraction of even degree the graded sign is always positive
in front of the reversed composition being subtracted. -/
def bracket {X : Type*} [Sub X] (P Q : X → X) (b : X) : X := P (Q b) - Q (P b)

omit [InnerProductSpace ℂ W] in
theorem contract_section (e : Module.Basis (Fin n) ℂ E) (a : W) :
    contract e (sectionValue a) = 0 := by
  simp [contract,sectionValue]
  rfl

/-- The curvature commutator acts by −iΛF. -/
theorem curvature_eq (A : OneForm E W) (x : E) (e : Module.Basis (Fin n) ℂ E) (a : W) :
    (bracket (curvatureWedge A x) (contract e) (sectionValue a)).1 = mean A x e a := by
  rw [bracket,contract_section]
  simp [curvatureWedge,contract,sectionValue,mean]

variable [FiniteDimensional ℂ W]

/-- The torsion commutator acts by the contracted three-form. -/
theorem three_eq (H : E → E → E → ℂ) (e : Module.Basis (Fin n) ℂ E) (a : W) :
    (bracket (contract e) (threeWedge H) (sectionValue a)).2.1 =
      Torsion.multiply (fun i => ∑ j, H (e i) (e j) (I • e j)) a := by
  rw [bracket,contract_section]
  ext i
  change (∑ j, H (e i) (e j) (I • e j) • a) - 0 = (∑ j, H (e i) (e j) (I • e j)) • a
  rw [sub_zero,Finset.sum_smul]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

local notation "N" => Module.finrank ℂ E
local notation "fr" => unitaryFrame Ω hΩ

/-- For k = −1 this is [Λ,(∂Ω)∧], and for k = 1 it is [Λ,(∂̄Ω)∧],
from degree zero to degree one. -/
def tau (k : ℝ) (p : S) (a : W) : Columns (Fin (N)) W :=
  let H := extDeriv (Coupling.Global.plot Ω (chartAt E p).symm) (chartAt E p p)
  (bracket (contract (fr p)) (threeWedge (Torsion.mixed H k)) (sectionValue a)).2.1

theorem tau_eq (k : ℝ) (p : S) (a : W) :
    tau Ω hΩ k p a = Torsion.multiply (Frame.lambdaType Ω hΩ k p) a := by
  exact three_eq _ _ _

theorem tau_adjoint (k : ℝ) (p : S) (a : W) (b : Columns (Fin (N)) W) :
    inner ℂ (tau Ω hΩ k p a) b =
      inner ℂ a (ContinuousLinearMap.adjoint (Torsion.multiply (Frame.lambdaType Ω hΩ k p)) b) := by
  rw [tau_eq,ContinuousLinearMap.adjoint_inner_right]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] in
theorem adjoint_section (L : E → Fin n → ℂ) (a : E → W) :
    adjointBlock L (fun y => (a y,0)) = 0 := by
  funext y
  simp [adjointBlock]

variable {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)

local notation "ctr" => (fun p : S => chartAt E p p)
local notation "z" => (fun p : S => ChernFrame.unitary (R p) u)

/-- Pairing with the two actual Lefschetz commutators on sections. -/
theorem graded_pair (p : S) :
    inner ℂ (gradedTorsion R u Ω hΩ p) (z p (ctr p)) =
      inner ℂ (WithLp.toLp 2 (fun j => prime (R p).A (z p) (ctr p) (fr p j)))
        (tau Ω hΩ (-1) p (z p (ctr p))) -
      inner ℂ (WithLp.toLp 2 (fun j => bar (R p).A (z p) (ctr p) (fr p j)))
        (tau Ω hΩ 1 p (z p (ctr p))) := by
  rw [gradedTorsion_eq,torsion,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,tau_eq,tau_eq]

end ZeroForm

end NonlinearBKNMorphism.Vanishing.Vector
