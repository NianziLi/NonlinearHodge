import ComplexFiberBundle.Geometry.HodgeVariation.CompareSignedFrames
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFramesEquality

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
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {L : ComplexLieChart e} {K : Subgroup G}

variable {P E S ι κ κ₀ F : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {u : FixedTensor ι E (Coord d)} {R : Set P}
local notation "Λ" => LieCharts.ofComplex e L
local notation "H" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open Dirichlet Dirichlet.Parametric
variable {κ' : Type*} {j' : CurveAtlas S κ'} {u' : FixedTensor ι E (Coord d)}

theorem smooth_mixed_coordinates
    (hj : CurveCompatible j D) (hj' : CurveCompatible j' D)
    (i : κ) (k : κ') (z : ℂ) (hz : z ∈ (j.e i).target)
    (hk : (j.e i).symm z ∈ (j'.e k).source) :
    ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z := by
  exact curve_image_smooth hj' (curve_preimage_smooth hj
    (z := id) (i := i) contDiffAt_id hz) hk

variable [ConnectedSpace S] {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {n : ℕ}

/-- Equality of the signed flat classes at the two marked complex
structures gives the actual moving solution for the original sign. -/
theorem solution_of_signed_frames (U : FramedAtlas A j H u) (V : FramedAtlas A j' H u')
    (pr : Principal A D H) (hg : ComplexSemisimple H 1)
    (hu : fixedPair A H 1 F u) (hv : fixedPair A H 1 F u')
    (hj : CurveCompatible j D) (hj' : CurveCompatible j' D)
    (σ : Isom.Cartan L K) (χ : FlatClass Λ S)
    (B : Module.Basis (Fin n) ℂ (Coord (Λ).dim))
    (Φ : Family M j) (v : M × W) (a b : κ → ℂ → Coord (Λ).dim)
    (h : admissible (Φ.m v.1) 1) :
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {Q : W → ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal (hg.groupFrame B) j P}
      {p : ∀ w, HiggsData (Q w).adjoint} {I : ∀ w, PrincipalJet (Q w).adjoint}
      {J' : AdjointFrames j' (Coord (Λ).dim)} {p' : HiggsData J'} {I' : PrincipalJet J'}
      (c : ∀ w, HitchinConnection (p w) (I w)) (C' : HitchinConnection p' I'),
      SignedFrame U pr hg σ χ (c v.2) → SignedFrame V pr hg σ χ C' →
      MovingRead p' (Φ.m v.1) a b →
      ReadsSolution Φ c (fun _ => a) (fun _ => b) v := by
  intro _ _ Q p I J' p' I' c C' h₀ h₁ hr
  have hcoord := smooth_mixed_coordinates hj hj'
  exact solution_of_compared_frames C' Φ c v a b h hcoord hr
    (compare_signed_frames U V pr hg hu hv hj hj' σ χ hcoord (c v.2) C' h₀ h₁)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
