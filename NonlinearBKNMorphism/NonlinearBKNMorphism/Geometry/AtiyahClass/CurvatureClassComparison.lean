import NonlinearBKNMorphism.Geometry.AtiyahClass.TangentCurvatureClass
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.TangentConnecting
import NonlinearBKNMorphism.Cohomology.Sheaves.SheafComparison

/-!
# Theorem 3.5 of Li–Sheng in sheaf cohomology

The left side is the Yoneda connecting image of the identity in the
Hom sequence of df. The right side is the class of a global closed
(0,1)-form defined by the KS and horizontal curvature formulas. The external
comparison identifies the cohomology of the total resolution with derived
sheaf cohomology and respects connecting maps on *all* global holomorphic
endomorphisms. Its hypotheses contain no connection or curvature.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace NonlinearHodge.PaperGeometry.Theorem35

open TopologicalSpace CoverDolbeault
open CategoryTheory
open scoped Manifold

universe u

variable {X S E B V ι I : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι}

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- On our model with corners, the tangent fiber has the model dimension. -/
scoped instance finiteDimensionalTangentFiber [FiniteDimensional ℂ B] (s : S) :
    FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) s) :=
  (inferInstance : FiniteDimensional ℂ B)

variable (P : Presentation (E := E) (B := B) f U V I)
variable (seq : TangentConnecting.Sequence (E := E) (B := B) f)
variable (comp : TangentConnecting.RegularPrecomposition P.holHom seq)

/-- A(X), defined from the sheaf short exact sequence and the identity of f*TS.
Neither a smooth connection nor a total-to-sheaf comparison enters here. -/
def A : Sheaf.H.{u+1} seq.coefficient.sheaf 1 :=
  SheafComparison.boundaryOfSection.{u,u,u+1} (X := X) (S := seq.shortComplex)
    (TangentConnecting.shortExact seq P.sigma comp) seq.identity

/-- Uniform naturality for the chosen comparison with derived sheaf cohomology.
The Čech connecting function in this statement is computed from the actual
local lifts σᵢ ∘ t for each endomorphism t. -/
abbrev ResolutionComparison :=
  SheafComparison.Comparison.{u,u,u+1,_,_}
    (TangentConnecting.shortExact seq P.sigma comp) (seq.base.sections ⊤)
    (Extension.H1 (bicomplex U P.dbar)) id
    (TangentConnecting.connecting seq P.holSmooth P.sigma comp P.dbar P.holKernel)

variable (cmp : ResolutionComparison P seq comp) (nabla : P.Connection)
  (slope : (i : ι) → U.U i → B → V) (chartRule : P.frames.Compatible P.dbar)

/-- [ℛ] is obtained from the global Dolbeault quotient by restriction to the
cover and the comparison of the total resolution with sheaf cohomology. -/
def RClass : Sheaf.H.{u+1} seq.coefficient.sheaf 1 :=
  cmp.totalToSheaf (GlobalDolbeault.globalToTotal U P.dbar
    (P.curvatureClass nabla slope chartRule))

theorem theorem_3_5 :
    A P seq comp = RClass P seq comp cmp nabla slope chartRule := by
  apply SheafComparison.boundary_eq_realization (X := X) (S := seq.shortComplex) cmp seq.identity
  exact (TangentConnecting.connecting_identity seq P.holSmooth P.sigma comp P.dbar
    P.holKernel).trans (P.in_total nabla slope chartRule)

/-- The sheaf class of the curvature is independent of the pure connection
and of the slope used to divide the KS and horizontal blocks. -/
theorem curvature_class_independent (other : P.Connection)
    (otherSlope : (i : ι) → U.U i → B → V) :
    RClass P seq comp cmp nabla slope chartRule = RClass P seq comp cmp other otherSlope chartRule :=
  (theorem_3_5 P seq comp cmp nabla slope chartRule).symm.trans
    (theorem_3_5 P seq comp cmp other otherSlope chartRule)

/-- The paper's tensor-coefficient form. Contraction identifies the sheaf
of f*Ω ⊗ T_{X/S} with the sheaf of vertical-valued homomorphisms. -/
theorem theorem_3_5_tensor [FiniteDimensional ℂ B] :
    seq.toTensorH1 (A P seq comp) =
      seq.toTensorH1 (RClass P seq comp cmp nabla slope chartRule) :=
  congrArg seq.toTensorH1 (theorem_3_5 P seq comp cmp nabla slope chartRule)

/-- An independent test of the interpretation of A: vanishing of the
curvature class in sheaf cohomology detects global holomorphic splittings. -/
theorem curvature_zero_iff_global_splitting :
    RClass P seq comp cmp nabla slope chartRule = 0 ↔ seq.HasGlobalSplitting := by
  rw [← theorem_3_5 P seq comp cmp nabla slope chartRule]
  exact seq.extensionClass_zero_iff_globalSplitting (TangentConnecting.shortExact seq P.sigma comp)

end NonlinearHodge.PaperGeometry.Theorem35
