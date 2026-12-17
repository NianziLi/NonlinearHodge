import ComplexFiberBundle.Geometry.WeilCriterion.WeilSemisimpleKernel
import ComplexFiberBundle.Algebra.LieGroups.SemisimpleFactorBridge
import ComplexFiberBundle.Algebra.LieGroups.ConnectedCartanFactors
import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalChartDifferential

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
open ComplexFiberBundle.Algebra.LieGroups.CartanFactors
open ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType (adjointAt)
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.CentralCoordinates
namespace ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open private identityComponentOfCenter from ComplexFiberBundle.Algebra.LieGroups.FiniteDerivedCoverKernel
open private inner_chart from ComplexFiberBundle.Geometry.HiggsBundles.AdjointBracketNormalization
open private adjointModel from ComplexFiberBundle.Algebra.LieGroups.SemisimpleFactorBridge

section Center
variable (G : ComplexManifold.{0}) [Group G.carrier] [ConnectedSpace G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
local notation "V" => G.model
local notation "H" => G.carrier
local notation "I" => 𝓘(ℂ,G.model)

omit [ConnectedSpace G.carrier] in
lemma adAtOne :
    HasMFDerivAt I 𝓘(ℂ,V →L[ℂ] V) (PrincipalGeometry.adjointTangent G) 1
      (infinitesimal (E := G.model) (chartAt V (1 : H))) := by
  let e := chartAt V (1 : H)
  let A : V → V →L[ℂ] V := fun z => adjointAt (L := V) (e.symm z)
  have dA : DifferentiableAt ℂ A (e 1) := (adjointModel G).differentiableAt (by simp)
  have hg : adjointField e = A := by
    funext z
    exact (inner_chart (L := V) (e.symm z)).fderiv
  unfold infinitesimal
  rw [hg]
  refine ⟨?_, dA.hasFDerivAt.hasFDerivWithinAt⟩
  apply (dA.continuousAt.comp (e.continuousAt (mem_chart_source V (1 : H)))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source V (1 : H))] with g hg
  change adjointAt (L := V) g = adjointAt (L := V) (e.symm (e g))
  rw [e.left_inv hg]

/-- The derivative kernel of Ad consists of actual central velocities.
The chart of the connected centre has derivative equal to the subspace inclusion. -/
lemma central_of_dAd_zero
    (X : V) (hx : mfderiv I 𝓘(ℂ,V →L[ℂ] V) (PrincipalGeometry.adjointTangent G) 1 X = 0) :
    X ∈ centralLie V H := by
  let e := chartAt V (1 : H)
  let K := lieCenter e
  rw [(adAtOne G).mfderiv] at hx
  let v : K := ⟨X,hx⟩
  have hm : ContMDiff ((I).prod I) I ∞ (fun p : H × H => p.1 * p.2) :=
    (contMDiff_mul I ⊤).of_le le_top
  have hi : ContMDiff I I ∞ (fun g : H => g⁻¹) :=
    (contMDiff_inv I ⊤).of_le le_top
  let : IsTopologicalGroup H := { continuous_mul := hm.continuous, continuous_inv := hi.continuous }
  obtain ⟨Z,hZ⟩ := identityComponentOfCenter H
  obtain ⟨p,d,hid,hd,_⟩ := centralInclusionAndAbelianCover.{0,0,0} V H hm hi Z hZ
  let f : K → H := fun w => Z.subtype (d w)
  have hf : f 0 = 1 := by change Z.subtype (d 0) = 1; rw [hid.2.1,map_one]
  have hdf : HasMFDerivAt 𝓘(ℂ,K) I f 0 K.subtypeL := by
    refine ⟨continuous_subtype_val.continuousAt.comp hid.2.2.2.self_of_nhds.1,?_⟩
    change HasFDerivWithinAt (fun x : K => chartAt V (f 0) (f x)) K.subtypeL (range (id : K → K)) 0
    rw [hf]
    exact hd.2.1.hasFDerivWithinAt
  intro g
  let R := fun x : H => x * g
  let L := fun x : H => g * x
  have eq : R ∘ f = L ∘ f := by
    funext w
    have hz : f w ∈ Subgroup.center H := by
      have hmem : f w ∈ (Z : Set H) := (d w).property
      rw [hZ] at hmem
      exact connectedComponentIn_subset _ _ hmem
    exact (Subgroup.mem_center_iff.mp hz g).symm
  have dr : MDifferentiableAt I I R (f 0) :=
    (hm.mdifferentiable (by simp) _).comp _ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have dl : MDifferentiableAt I I L (f 0) :=
    (hm.mdifferentiable (by simp) _).comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h := congrArg (fun a : K → H => mfderiv 𝓘(ℂ,K) I a 0 v) eq
  rw [mfderiv_comp _ dr hdf.mdifferentiableAt,mfderiv_comp _ dl hdf.mdifferentiableAt,
      hdf.mfderiv,hf] at h
  exact h

theorem adjointKernel {r : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {S : Type} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    (hG : HolMul V H) (hm : HolMul F S) (ss : Semisimple F S)
    (q : Torus r × S →* H) (hq : FiniteCentralQuotient V F q)
    (X : V) (hx : mfderiv I 𝓘(ℂ,V →L[ℂ] V) (PrincipalGeometry.adjointTangent G) 1 X = 0) :
    X ∈ Set.range (mfderiv 𝓘(ℂ,Vec r) I (fun z => q (centralExponential z)) 0) := by
  have he : (fun z => q (centralExponential z)) = torusParam q := by
    funext z
    apply congrArg q
    exact Prod.ext (funext fun i => Units.ext rfl) rfl
  rw [he]
  exact centralVelocityInTorus hG hm ss q hq (central_of_dAd_zero G X hx)

end Center
end ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
end
