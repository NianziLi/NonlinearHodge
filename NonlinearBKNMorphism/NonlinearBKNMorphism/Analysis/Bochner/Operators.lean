import NonlinearBKNMorphism.Analysis.Bochner.Norm
import NonlinearBKNMorphism.Geometry.Sections.FirstOrderReal

/-!
# BKN in the quotient description of the two operators

The norm is read off from the inverse to the real-to-(1,0) graph.
This identifies the norm of the projected operators from Section 2.2
with the quantities used in the real tangent proof.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open MeasureTheory NonlinearBKNMorphism.Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)


/-- The unique real vertical vector representing a (1,0)-vector. -/
def realRepresentative (x : X) (a : P.T10 x) : verticalSpace B V P.f x :=
  Classical.choose a.property

theorem graph10_representative (x : X) (a : P.T10 x) :
    graph10 P x (realRepresentative x a) = a :=
  Subtype.ext (Classical.choose_spec a.property).symm

theorem realRepresentative_graph10 (x : X) (r : verticalSpace B V P.f x) :
    realRepresentative x (graph10 P x r) = r :=
  graph10_injective P x (graph10_representative x _)

/-- The Hermitian squared norm on the holomorphic vertical tangent. -/
def verticalNormSq (x : X) (a : P.T10 x) : ℝ :=
  g.omegaRel.form x (realRepresentative x a) (P.J x (realRepresentative x a))

variable (A : AlmostConnection P) (D : QuotientDbar P)

def partialOpSq (e : Module.Basis (Fin n) ℂ B) (s : S) : ℝ :=
  ∑ i, verticalNormSq g (u.map s) (partialOp P u A s (e i))

def dbarOpSq (e : Module.Basis (Fin n) ℂ B) (s : S) : ℝ :=
  ∑ i, verticalNormSq g (u.map s) (dbar P u D s ⟨incl01 (e i), e i, rfl⟩)

theorem partialOpSq_eq (hA : InducesPartial P H A) (e : Module.Basis (Fin n) ℂ B) (s : S) :
    partialOpSq g u A e s = partialSq g u H e s := by
  simp only [partialOpSq, verticalNormSq, partialOp_real P u H A hA,
    realRepresentative_graph10, partialSq, normSq]

theorem dbarOpSq_eq (hD : InducesDbar P H D) (e : Module.Basis (Fin n) ℂ B) (s : S) :
    dbarOpSq g u D e s = dbarSq g u H e s := by
  simp only [dbarOpSq, verticalNormSq, dbar_real P u H D hD,
    realRepresentative_graph10, dbarSq, normSq]

/-- Proposition 3.1 with ∂ and ∂̄ defined independently by their
quotient splittings and induced by the same horizontal lift. -/
theorem nonlinearBKN (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hW : Induces g H W) (s : S) (e : Module.Basis (Fin n) ℂ B) :
    partialOpSq g u A e s - dbarOpSq g u D e s =
      contraction e (sectionForm u W s - horizontalForm u H W s) := by
  rw [partialOpSq_eq g u H A hA, dbarOpSq_eq g u H D hD]
  exact section_pointwise_identity g u H W hW s e

/-- Corollary 3.3 in the same notation, for continuous scalar densities
on a compact base. -/
theorem nonlinearBKNEnergy [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hn : 0 < n) (fr : S → Module.Basis (Fin n) ℂ B)
    (hp : Continuous (fun t => partialOpSq g u A (fr t) t))
    (hq : Continuous (fun t => dbarOpSq g u D (fr t) t))
    (hα : Continuous (fun t => contraction (fr t) (sectionForm u W t)))
    (hβ : Continuous (fun t => contraction (fr t) (horizontalForm u H W t))) :
    (∫ t, partialOpSq g u A (fr t) t ∂μ) - (∫ t, dbarOpSq g u D (fr t) t ∂μ) =
      (n : ℝ) * (degree μ fr (sectionForm u W) - degree μ fr (horizontalForm u H W)) := by
  simp only [partialOpSq_eq g u H A hA, dbarOpSq_eq g u H D hD] at hp hq ⊢
  exact compact_energy_identity g u H W μ hW hn fr hp hq hα hβ

end NonlinearBKNMorphism.Bochner
