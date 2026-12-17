import ComplexFiberBundle.Geometry.HodgeVariation.NegativeCharacterFamily
import ComplexFiberBundle.Geometry.HodgeVariation.NegativeNativeData

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

/-- On the actual marked central fiber, realize every vertical
parameter by the negative flat reading and the positive Higgs field
in one and the same compact reduction. -/
theorem native_negative_family {W : Type*} [NormedAddCommGroup W] {m : ℕ}
    (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (δ : bundleLabels A genus L s ss) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let P := toModel (SmoothModel.rep δ).pr
    ∀ (O : FiniteSlices (Representatives.ambient hg c P)) (i : O.I),
      Representatives.CenterCharts.{_,_,_,uE,u,w,0} hg c P O R.T →
      O.label i 0 ∈ range (Representatives.forget hg c P) →
      ∀ u : W → Coord (O.d i), u 0 = 0 → ContinuousAt u 0 →
      (∀ᶠ w in 𝓝 0, O.baseExpression i Sigma.fst R.T (u w) = O.baseExpression i Sigma.fst R.T 0) →
      ∀ B : Module.Basis (Fin m) ℂ (Coord d),
    hc.NativeNegativeConnections ss χ Hₛ K σ δ O i u B := by
  intro top hg P O i h h₀ u hu hd hπ B
  let _ : NormedAddCommGroup (ℂ × Coord d) := inferInstance
  let _ : NormedSpace ℂ (ℂ × Coord d) := inferInstance
  let _ : CompleteSpace (ℂ × Coord d) := inferInstance
  unfold NativeNegativeConnections
  intro _ _ j χ' A' pr
  let _ := charts A (Common.fiber_nonempty genus) s
  let _ : T2Space (CurveFiber f s) := (centerHomeo (A.localChart s)).isEmbedding.t2Space
  let _ : CompactSpace (CurveFiber f s) := (compact_regular A s).1
  let _ : LocallyPathConnectedSpace (CurveFiber f s) := ChartedSpace.locallyPathConnectedSpace ℂ _
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let _ : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  have hp := Representatives.marked_base hg c P O h i
  have hF := FramedAtlas.negative_character_family (A := A') (F := ℂ × Coord (LieCharts.ofComplex e L).dim)
    (L := L) (b := c) (O := O) (i := i)
    hp h.localFamilies h₀ u hu hd hπ j.cover j.compatible pr (hc.center_curve_compatible _)
    σ ss B χ' (hc.fixedClass_reads ss χ Hₛ K σ hh ht δ _)
  exact hF

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
