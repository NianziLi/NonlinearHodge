import NonlinearBKNMorphism.Examples.Morphisms.NoncompactFiberMetric
import NonlinearBKNMorphism.Examples.Subfibrations.UniformProduct

/-!
# Harmonic target charts of Example 6.13

Use translated base charts and a unit disk in each fiber coordinate.
The Fubini–Study fiber metric, product connection and zero Higgs field
give a harmonic family on the full bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Sections Graphs Graphs.Hamiltonian Bochner
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open Elliptic Translation DegreeChange
open Subexamples.MultiSection hiding productConnection
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

/-- The zero field in the complex vertical bundle. -/
def targetAlmostHiggs : AlmostHiggsField targetBundle :=
  productAlmostHiggs Torus Sphere ℂ

theorem target_field_zero (x : Target) : targetAlmostHiggs.field x = 0 := rfl

theorem target_realHiggs : realHiggs targetBundle targetAlmostHiggs = targetTensor := rfl

theorem target_conjugate : SmoothConjugateField targetBundle 0 :=
  productConjugateSmooth Torus Sphere ℂ

theorem target_shifted :
    shiftedHorizontal targetBundle productConnection targetAlmostHiggs 0 target_conjugate =
      targetHorizontal := product_shifted Torus Sphere ℂ

theorem target_inducedJ : Graphs.inducedJ targetBundle productConnection = targetJ := by
  have h : ∀ J K : TotalJ targetBundle, J.J = K.J → J = K := by
    rintro ⟨A,_,_,_⟩ ⟨B,_,_,_⟩ e
    change A = B at e
    subst B
    rfl
  apply h
  funext x
  exact LinearMap.ext fun v => product_inducedJ (E := ℂ) x v

theorem target_totalConnection :
    totalConnection targetBundle productConnection targetAlmostHiggs 0 target_conjugate =
      productConnection := by
  have h : ∀ H K : RealConnection ℂ ℂ targetBundle.f, H.lift = K.lift → H = K := by
    rintro ⟨_,A,_,_⟩ ⟨_,B,_,_⟩ e
    change A = B at e
    subst B
    rfl
  exact h _ _ (congrArg Horizontal.lift target_shifted)

/-- The harmonic structure on the actual target of the descended morphism. -/
def targetHarmonicCharts :
    HarmonicCharts targetFiberMetric productConnection targetAlmostHiggs 0
      (fun x => diskBox ℂ (localDisk x.1)) (fun _ => Sphere) :=
  productHarmonicCharts (S := Torus) sphereFS_kahler.1 sphereFS_kahler.2

attribute [local instance] chartsModule chartsTower

theorem target_potential : realPotential targetHarmonicCharts.presentation = 0 :=
  product_potential (S := Torus) sphereFS_kahler.1 sphereFS_kahler.2

theorem target_coupling : targetHarmonicCharts.coupling = targetForm :=
  product_coupling (S := Torus) sphereFS_kahler.1 sphereFS_kahler.2

theorem target_corrected : Corrected targetHarmonicCharts.presentation targetForm 0 :=
  product_corrected (S := Torus) sphereFS_kahler.1 sphereFS_kahler.2

theorem target_harmonic (x : Target) :
    (targetHarmonicCharts.presentation x).Flat ∧ (targetHarmonicCharts.presentation x).Higgs :=
  ⟨targetHarmonicCharts.flat x,targetHarmonicCharts.higgs x⟩

end NonlinearBKNMorphism.GraphDegree.Noncompact
