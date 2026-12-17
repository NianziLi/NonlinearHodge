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
open private inner_chart from ComplexFiberBundle.Geometry.HiggsBundles.AdjointBracketNormalization
open private evalBracket from ComplexFiberBundle.Algebra.LieGroups.SemisimpleFactorBridge

section Intrinsic
variable (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "V" => G.model
local notation "H" => G.carrier
local notation "I" => 𝓘(ℂ,G.model)

lemma centeredAd (g : H) : (originChart V H).adjoint g = adjointAt (L := V) g := by
  let e := chartAt V (1 : H)
  let a := e 1
  let T := fun z : V => z + a
  have ht : HasFDerivAt T (ContinuousLinearMap.id ℂ V) 0 :=
    (hasFDerivAt_id (0 : V)).add_const a
  have hd := inner_chart (L := V) g
  rw [show (chartAt V (1 : H)) 1 = T 0 by exact (zero_add a).symm] at hd
  exact ((hd.comp (0 : V) ht).sub_const a).fderiv

lemma centeredBracket (x y : V) :
    (originChart V H).bracket x y = groupBracket V H x y := by
  let e := chartAt V (1 : H)
  have he : (fun z => (originChart V H).adjoint ((originChart V H).pt z)) =
      (fun z : V => adjointAt (L := V) (e.symm (z + e 1))) :=
    funext fun z => centeredAd G _
  unfold IdentityChart.bracket IdentityChart.infinitesimal
  rw [he, evalBracket G]
  change fderiv ℂ (fun z : V => adjointAt (L := V) (e.symm (z + e 1))) 0 x y =
    fderiv ℂ (fun z : V => adjointAt (L := V) (e.symm z)) (e 1) x y
  let f : V → V →L[ℂ] V := fun z => adjointAt (L := V) (e.symm z)
  change fderiv ℂ (fun z : V => f (z + e 1)) 0 x y = fderiv ℂ f (e 1) x y
  rw [fderiv_comp_add_right, zero_add]

theorem intrinsicKernel [ConnectedSpace H] (hs : Semisimple V H)
    {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [SimplyConnectedSpace U]
    (u : U →* H) (hu : IsCoveringMap u) : Finite u.ker := by
  let L := GroupLieAlgebra I H
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ V)
  let : LieAlgebra.IsSemisimple ℂ L := semisimpleIdentity G hs
  let i : L ≃ₗ[ℂ] V := LinearEquiv.refl ℂ V
  have hb : (originChart V H).Models i := by
    intro x y
    exact (canonicalBracket G x y).symm.trans (centeredBracket G x y).symm
  let : IsTopologicalGroup H :=
    { continuous_mul := (contMDiff_mul I ⊤).continuous
      continuous_inv := (contMDiff_inv I ⊤).continuous }
  exact semisimpleFiniteKernel i hb LieAlgebra.radical_eq_bot u hu
end Intrinsic

end ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
end
