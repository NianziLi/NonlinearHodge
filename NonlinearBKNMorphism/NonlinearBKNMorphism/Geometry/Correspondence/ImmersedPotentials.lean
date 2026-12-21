import NonlinearBKNMorphism.Geometry.Correspondence.SubfibrationGeometry

/-!
# Horizontal potentials on an immersed family

The data on the original bundle are the same as those used on either
factor of a graph. We pull the Hamiltonian tests back through the actual
immersion and use the unshifted connection for the normal lifts.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}



namespace ImmersedFamily

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Hermitian _ (P.J x)}
    {e : (x : X) → Hermitian.Model (m x) (firstDim P x)}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : ImmersedFamily I D T) (d : FactorData I θ H m e Ω ζ L)
    {a n : ℕ}


theorem compatible {k : ℕ} (v : T → Fin k → D) (r : T → Fin k → B)
    (hp : ∀ x j, F.π x (v x j) = r x j) :
    Frame.Compatible (L := fun x => L (F.u x)) (fun x j => ((F.jet θ H e) x).op.atVector (v x j))
      (fun x j => d.dir (F.u x) (r x j)) where
  theta x j := by
    change TypeParts.hol ((F.jet θ H e) x).K (F.π x (v x j)) = _
    rw [hp, (F.shift_parts θ H e x _).1, d.theta]
  thetaBar x j := by
    change TypeParts.anti ((F.jet θ H e) x).K (F.π x (v x j)) = _
    rw [hp, (F.shift_parts θ H e x _).2, d.bar]
  preserves _ _ := d.preserves _ _
  pseudo _ _ := d.pseudo _ _

theorem ambient (x : T) (r s : B) {h : X → ℝ} {z : L (F.u x)} {q : ℝ}
    (t : HamiltonianJet (H.unshift I θ) (F.u x) s (m (F.u x)) (e (F.u x))
      (d.dir (F.u x) r) z q h) :
    AmbientJet (F.realization θ H e) x s h ((d.dir (F.u x) r).ev z) ((d.dir (F.u x) r).μ z) q where
  value := t.value
  diff := t.diff
  parallel := t.parallel
  vertical v := by
    obtain ⟨a,rfl⟩ := (e (F.u x)).toEuclidean.surjective v
    change mvfderiv 𝓘(ℝ,B × V) h (F.u x)
      (F.inclusion e x ((e (F.u x)).toEuclidean a)) = _
    rw [F.iota_coord]
    exact t.vertical a

variable [MeasurableSpace D] [MeasurableSpace T] {ν : Measure D} {σ : Measure T}
    {A : VolumeAtlas σ ν} (b : T → Module.Basis (Fin a) ℂ B)
    (g : HorizontalBalance (n := a) A B n
      (fun x j => ((F.jet θ H e) x).horizontal (b x j))
      (fun x j => ((F.jet θ H e) x).horizontal (Complex.I • b x j)))

/-- Hamiltonian covectors written in local charts. The two tests are on
the ambient bundle. No integral or time-dependent family occurs. -/
structure Potentials where
  h : Fin A.count → X → B →L[ℝ] ℝ
  smooth : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (h i ∘ F.u ∘ (A.patch i).chart.symm) y
  tests : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    ChartTests (H.unshift I θ) (F.u x) (b x j) (h i) (m (F.u x)) (e (F.u x))
      (d.dir (F.u x) (b x j)) (g.v i x j) (g.w i x j)

variable {F d b g}
namespace Potentials

variable (p : F.Potentials d b g)

def pullback : HorizontalPotentials (J := (F.jet θ H e)) (M := F.Space) (L := fun x => L (F.u x))
    b (fun x j => d.dir (F.u x) (b x j)) (F.realization θ H e) g where
  h := p.h
  smooth := p.smooth
  tests i x hx j := by
    obtain ⟨δ,h₁,h₂⟩ := p.tests i x hx j
    exact ⟨δ, F.ambient d x _ _ h₁, F.ambient d x _ _ h₂⟩

variable [BorelSpace D] [Measure.IsAddHaarMeasure ν] [OpensMeasurableSpace T]
    [FiniteDimensional ℝ D] [FiniteDimensional ℂ D]

include p in
/-- The flat-to-Higgs part of §5.35 for the submersion case. -/
theorem flat_to_higgs (flat : F.IsFlat H) : F.IsHiggs θ := by
  apply (F.higgs_iff θ H e).mpr
  exact p.pullback.horizontal_flat_to_higgs
    (F.compatible d _ _ (fun x j => ((F.jet θ H e) x).projects (b x j))) ((F.flat_iff θ H e).mp flat)

end Potentials
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
