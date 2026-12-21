import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianStructure
import NonlinearBKNMorphism.Geometry.Subfibrations.JointCover

/-! # Integrable pullback Dolbeault operators over arbitrary holomorphic maps -/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
attribute [local instance] baseChangeRank baseChangeReal

open Graphs
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.DolbeaultOperators

local notation "C" => Cartesian p P.f
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

set_option maxHeartbeats 1200000

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)


private def canonical (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    (M : Type*) [TopologicalSpace M] [ChartedSpace D M]
    [IsManifold 𝓘(ℝ,D) ∞ M] [IsManifold 𝓘(ℂ,D) 1 M] :
    Cover (fun x : M => (complexJ D M).J x) D where
  atPoint x :=
    { e := chartAt D x
      forward := fun _ hy => contMDiffOn_chart.contMDiffAt ((chartAt D x).open_source.mem_nhds hy)
      inverse := fun _ hy =>
        contMDiffOn_chart_symm.contMDiffAt ((chartAt D x).open_target.mem_nhds hy)
      cr := fun _ hy v => complexJ_mfderiv
        ((mdifferentiable_chart (I := 𝓘(ℂ,D)) x).mdifferentiableAt hy)
        ((mdifferentiable_chart (I := 𝓘(ℝ,D)) x).mdifferentiableAt hy) v }
  mem _ := mem_chart_source _ _

theorem pull_cover (I : TotalJ P) (A : Cover I.endomorphism (Model (B × V))) (hA : A.Smooth) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∃ T : Cover (pullJ P p hp hol I).endomorphism (Model E), T.Smooth ∧
      (letI := T.charts
       letI := A.charts
       IsManifold 𝓘(ℂ,Model E) 1 C ∧ MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,D) («over» p P.f) ∧
       MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,Model (B × V)) (forget p P.f)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have hs := smooth P p hp
  have h := projections_pseudo P p hp hol I
  have hD : (canonical D M).Smooth := fun _ => contMDiffOn_chart
  obtain ⟨T,hT⟩ := cover_of_joint_injection (J := (pullJ P p hp hol I).endomorphism)
    (canonical D M) A hD hA hs.left hs.right hs.injection h.1 h.2
  exact ⟨T,hT,T.manifold,T.holomorphic_base (hs.left.mdifferentiable (by simp)) h.1,
    T.holomorphic A (hs.right.mdifferentiable (by simp)) h.2⟩

theorem pull_integrable (d : QuotientDbar P)
    (hd : BracketClosed B V (antiPlane P d)) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ d' : QuotientDbar (bundle P p hp),
      dolbeaultJ (bundle P p hp) d' = pullJ P p hp hol (dolbeaultJ P d) →
      BracketClosed D V (antiPlane (bundle P p hp) d') := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro d' he
  rw [DolbeaultModel.cover_iff,he]
  obtain ⟨A,hA⟩ := (DolbeaultModel.cover_iff P d).mp hd
  obtain ⟨T,hT,_⟩ := pull_cover P p hp hol (dolbeaultJ P d) A hA
  exact ⟨T,hT⟩

include hol in
theorem quotient_pullback_integrable (H : RealConnection B V P.f)
    (d : QuotientDbar P) (hd : InducesDbar P H d)
    (hi : BracketClosed B V (antiPlane P d)) :
    letI := atlas P p hp
    letI := manifold P p hp
    BracketClosed D V (antiPlane (bundle P p hp)
      (RealConnection.quotientDbar (bundle P p hp) (connection P p hp H))) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact pull_integrable P p hp hol d hi _ (quotient_pullback P p hp hol H d hd)

end Cartesian
end NonlinearBKNMorphism.Subfibrations
