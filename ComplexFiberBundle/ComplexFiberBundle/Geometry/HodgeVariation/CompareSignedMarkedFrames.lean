import ComplexFiberBundle.Geometry.HodgeVariation.CompareSignedFrames
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParallelFrameComparison
import ComplexFiberBundle.Geometry.HodgeVariation.PullHitchinConnection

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

variable {T P' E' F' ι' κ' κ₀' : Type*} [TopologicalSpace T] [TopologicalSpace P']
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [CompleteSpace F'] {A' : Atlas P' E' T G ι'} {j' : CurveAtlas T κ'}
  {D' : Charts T (Fin 2 → ℝ) κ₀'} {u' : FixedTensor ι' E' (Coord d)}

/-- Comparison of signed readings in unrelated bundle presentations
on homeomorphic marked surfaces. The flat classes agree after pullback. -/
theorem compare_signed_marked_frames (α : S ≃ₜ T) (U : FramedAtlas A j H u) (V : FramedAtlas A' j' H u')
    (pr : Principal A D H) (pr' : Principal A' D' H) (hg : ComplexSemisimple H 1)
    (hu : fixedPair A H 1 F u) (hv : fixedPair A' H 1 F' u')
    (hj : CurveCompatible j D) (hj' : CurveCompatible j' D')
    (σ : Isom.Cartan L K) (χ : FlatClass Λ S) (χ' : FlatClass Λ T)
    (he : χ = pullClass Λ α χ')
    (hcoord : ∀ i k z, z ∈ (j.e i).target → α ((j.e i).symm z) ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k (α ((j.e i).symm w))) z) :
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j (Coord (Λ).dim)} {p : HiggsData J} {I : PrincipalJet J}
      {J' : AdjointFrames j' (Coord (Λ).dim)} {p' : HiggsData J'} {I' : PrincipalJet J'}
      (C : HitchinConnection p I) (C' : HitchinConnection p' I'),
    SignedFrame U pr hg σ χ C → SignedFrame V pr' hg σ χ' C' →
      ComparedFrames C (RelativeJoint.Coordinates.pullConnection α C') := by
  intro _ _ J p I J' p' I' C C' h h'
  obtain ⟨hJ,a,f,ha,h₀⟩ := SignedFrame.velocity U pr hg hu hj σ χ C h
  obtain ⟨hJ',a',f',ha',h₁⟩ := SignedFrame.velocity V pr' hg hv hj' σ χ' C' h'
  obtain ⟨M,hl,ht,hs,hd⟩ := marked_parallel_frame_comparison α h₀ h₁
    (ha.trans (he.trans (congrArg (pullClass Λ α) ha'.symm))) hcoord
    (flat_z_smooth C) (flat_bar_smooth p) (flat_z_smooth C') (flat_bar_smooth p')
  refine ⟨M,hl,?_,hs,hd⟩
  change ∀ i k m n x, x ∈ (j.e i).source → α x ∈ (j'.e k).source →
    x ∈ (j.e m).source → α x ∈ (j'.e n).source → ∀ v,
    M i k x (J'.g k n (α x) v) = J.g i m x (M m n x v)
  rw [hJ,hJ']
  exact ht

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
