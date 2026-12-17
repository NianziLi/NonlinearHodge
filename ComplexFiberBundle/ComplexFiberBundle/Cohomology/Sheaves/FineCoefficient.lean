import ComplexFiberBundle.Cohomology.Sheaves.SheafH1Vanishing
import ComplexFiberBundle.Cohomology.Sheaves.SheafEnoughInjectives
import ComplexFiberBundle.Geometry.ComplexBundles.GlueLocalLifts
import ComplexFiberBundle.Geometry.ComplexBundles.PartitionContraction
import ComplexFiberBundle.Geometry.ComplexBundles.SmoothWeights

/-!
# First cohomology of a sheaf admitting partitions of unity

On any short exact sequence starting with the coefficient sheaf, local lifts
of a global quotient section differ by a cocycle. A partition kills the cocycle
and the corrected lifts glue. An injective embedding then gives degree-one
vanishing of the Ext group defining sheaf cohomology in mathlib.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.FineCoefficient

open CoverDolbeault

universe u
variable {X : TopCat.{u}} {F : X → Type u}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  (P : Forms F) (loc : AnalyticResolution.Local P)

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X
local instance : EnoughInjectives (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardEnoughInjectives X

/-- All global sections lift across any extension whose kernel admits a regular
partition of unity on each point-indexed cover. -/
theorem surjective_of_partitions {M N : SheafComparison.AbSheaf.{u,u} X}
    (i : (AnalyticResolution.regularSheaf P loc).sheaf ⟶ M)
    (q : M ⟶ N) (w : i ≫ q = 0) (h : (ShortComplex.mk i q w).ShortExact)
    (parts : ∀ U : OpenCover X X, ∃ ρ : PartitionOfUnity X X Set.univ,
      ρ.IsSubordinate (fun j => (U.U j : Set X)) ∧ PartitionContraction.WeightRegular P ρ) :
    Function.Surjective (q.hom.app (op ⊤)) := by
  apply GlueLocalLifts.surjective_of_coboundaries P loc i q w h
  intro U c hc
  obtain ⟨ρ, hρ, mul⟩ := parts U
  exact PartitionContraction.coboundary_of_cocycle P U ρ hρ loc mul c hc

/-- Vanishing in the actual first sheaf cohomology group of a sheaf admitting
regular partitions. -/
theorem h1_vanishes_of_partitions
    (parts : ∀ U : OpenCover X X, ∃ ρ : PartitionOfUnity X X Set.univ,
      ρ.IsSubordinate (fun j => (U.U j : Set X)) ∧ PartitionContraction.WeightRegular P ρ) :
    Subsingleton (Sheaf.H.{u+1} (AnalyticResolution.regularSheaf P loc).sheaf 1) := by
  let A := (AnalyticResolution.regularSheaf P loc).sheaf
  apply (SheafH1Vanishing.subsingleton_iff_injective_cokernel_surjective A).2
  exact surjective_of_partitions P loc (Injective.ι A) (cokernel.π (Injective.ι A))
    (cokernel.condition _) (SheafH1Vanishing.injectiveSequence_shortExact A) parts

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) 1 X] [T2Space X] [SigmaCompactSpace X]

/-- On a Hausdorff σ-compact complex manifold, a local sheaf of coefficient
fields closed under smooth scalar multiplication has vanishing first cohomology. -/
theorem h1_vanishes
    (mul : ∀ (g : X → ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ g →
      ∀ (O : Opens X) (s : Section P O),
        (fun x : O => (g x.val : ℂ) • s.val x) ∈ P.regular O) :
    Subsingleton (Sheaf.H.{u+1} (AnalyticResolution.regularSheaf P loc).sheaf 1) :=
  h1_vanishes_of_partitions P loc fun U => SmoothWeights.exists_regularPartition (E := E) P U mul

end NonlinearHodge.PaperGeometry.FineCoefficient
