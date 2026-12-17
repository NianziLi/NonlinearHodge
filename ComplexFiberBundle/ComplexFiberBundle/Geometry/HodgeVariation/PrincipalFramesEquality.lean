import ComplexFiberBundle.Geometry.HodgeVariation.HitchinOfFixedHodge
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsPrincipalComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {L : ComplexLieChart e} {K : Subgroup G}

variable {P E S ι κ κ₀ F : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {u : FixedTensor ι E (Coord d)} {R : Set P}
local notation "Λ" => LieCharts.ofComplex e L
local notation "H" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)


open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap


private theorem adjoint_ext {X ι L : Type*} [TopologicalSpace X] [LieRing L] [LieAlgebra ℂ L]
    {j : CurveAtlas X ι} {V W : AdjointFrames j L} (h : ∀ i k x u, V.g i k x u = W.g i k x u) :
    V = W := by
  have h' : V.g = W.g := funext fun i => funext fun k => funext fun x =>
    LinearEquiv.ext (h i k x)
  cases V
  cases W
  simp only at h'
  cases h'
  rfl

variable {m : ℕ} {κ₁ : Type*} {l : CurveAtlas S κ₁}

theorem principal_frames_eq (U : FramedAtlas A l H u)
    (pr : Principal A D H) (ss : SemisimpleGroup G)
    (B : Module.Basis (Fin m) ℂ (Coord (Λ).dim)) :
    let hg := LieCharts.complexSemisimple Λ ss
    letI : LieRing (Coord (Λ).dim) := hg.chartRing
    letI : LieAlgebra ℂ (Coord (Λ).dim) := hg.chartAlgebra
    (U.asPrincipal pr hg B).adjoint = U.asAdjoint pr hg := by
  intro hg
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  apply adjoint_ext
  intro i k x v
  change (hg.groupFrame B).Ad (U.ratio pr i (U.sectionAt k x)) v =
    adjointAt H 1 (U.ratio pr i (U.sectionAt k x)) v
  exact DFunLike.congr_fun (hg.groupFrame_adj B (U.ratio pr i (U.sectionAt k x))) v

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

