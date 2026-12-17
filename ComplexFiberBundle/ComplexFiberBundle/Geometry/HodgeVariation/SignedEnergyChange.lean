import ComplexFiberBundle.Geometry.HodgeVariation.CompareSignedMarkedFrames
import ComplexFiberBundle.Geometry.HodgeVariation.ComparedEnergyNorm

noncomputable section
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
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

variable [CompactSpace S] [ConnectedSpace S] [T2Space S]

/-- Invariance of the marked harmonic energy under changes of the
surface, the bundle presentation, the harmonic reduction and the
integration partition for one signed flat class. -/
theorem signed_energy_change (α : S ≃ₜ T) (U : FramedAtlas A j H u) (V : FramedAtlas A' j' H u')
    (pr : Principal A D H) (pr' : Principal A' D' H) (ss : SemisimpleGroup G)
    (hu : fixedPair A H 1 F u) (hv : fixedPair A' H 1 F' u')
    (hj : CurveCompatible j D) (hj' : CurveCompatible j' D')
    (σ : Isom.Cartan L K) (χ : FlatClass Λ S) (χ' : FlatClass Λ T)
    (he : χ = pullClass Λ α χ')
    (hcoord : ∀ i k z, z ∈ (j.e i).target → α ((j.e i).symm z) ∈ (j'.e k).source →
      DifferentiableAt ℂ (fun w => j'.e k (α ((j.e i).symm w))) z)
    (N : Partition j) (N' : Partition j') :
    let hg := LieCharts.complexSemisimple Λ ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j (Coord (Λ).dim)} {p : HiggsData J} {I : PrincipalJet J}
      {J' : AdjointFrames j' (Coord (Λ).dim)} {p' : HiggsData J'} {I' : PrincipalJet J'}
      (C : HitchinConnection p I) (C' : HitchinConnection p' I'),
    SignedFrame U pr hg σ χ C → SignedFrame V pr' hg σ χ' C' →
      fixedNorm N p = fixedNorm N' p' := by
  intro hg inst₁ inst₂ J p I J' p' I' C C' h h'
  have hs : ∀ i k z, z ∈ (j.e i).target → α ((j.e i).symm z) ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k (α ((j.e i).symm w))) z := by
    intro i k z hz hk
    let φ := fun w => j'.e k (α ((j.e i).symm w))
    have ht : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w := by
      filter_upwards [(j.e i).open_target.eventually_mem hz,
        (α.continuous.continuousAt.comp ((j.e i).continuousAt_symm hz)).eventually
          ((j'.e k).open_source.eventually_mem hk)] with w hw hw'
      exact hcoord i k w hw hw'
    obtain ⟨B,hB,ho,hz'⟩ := mem_nhds_iff.mp ht
    have hd : DifferentiableOn ℂ φ B := fun w hw =>
      (show DifferentiableAt ℂ φ w from hB hw).differentiableWithinAt
    exact ((differentiableOn_contDiffOn_complex ho hd).contDiffAt
      (ho.mem_nhds hz')).restrict_scalars ℝ
  have ha := compare_signed_marked_frames α U V pr pr' hg hu hv hj hj' σ χ χ' he hs C C' h h'
  let B := Pi.basisFun ℂ (Fin d)
  have heq : J = (U.asPrincipal pr hg B).adjoint :=
    h.1.trans (U.principal_frames_eq pr ss B).symm
  subst J
  exact fixed_norm_of_compared (Q:=U.asPrincipal pr hg B) α C C' N N' hcoord hs ha

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
