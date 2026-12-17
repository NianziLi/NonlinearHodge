import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseHamiltonianData
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGlobalHarmonicForm

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer MetricInFrames)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent

open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (PrincipalTotal evaluateP)
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese


variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "V" => Coord n
local notation "F" => fiberManifold n Y

section ReducedForms
variable [CompactSpace Y]
  {S P H X : ComplexManifold.{0}} [Group H.carrier]
  [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [MulAction H.carrier Y]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [SecondCountableTopology J]
  [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {φ : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

omit [IsTopologicalGroup G.carrier] [SecondCountableTopology J] in
/-- A reduction whose action factors through isometries in the Albanese kernel yields a
relatively Kähler form. Its evaluation in every reduced frame represents
the original Kähler form. -/
theorem albaneseCoupling
    (A : Action n Y (complexFrame G)) (ho : Kahler om)
    (hA : ∀ X, A.rho X ∈ albaneseFields n Y) (r : ℝ)
    (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (om c) x = r)
    (Q : AssociatedQuotient φ V X.model Y X.carrier)
    (i : WeakReduction φ J K D R) (hs : i.split)
    (κ : J →* G.carrier)
    (hκ : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun k => κ k))
    (he : ∀ k y, (A.act (κ k)).e y = i.hom k • y)
    (hk : ∀ k, pull (A.act (κ k)) om = om) :
    ∃ η : RelativeKahlerOn Q,
      (∀ p : R, Represents (pullAlong V (fun y : Y => Q.q (i.inc p,y)) η.form) om) ∧
      (∀ (s : S.carrier) (p : P.carrier) (hp : φ.proj p = s),
        letI : ChartedSpace V {x : X.carrier // Q.f x = s} :=
          (frameHomeomorph (Y := F) Q p s hp).chartedSpace
        ScalarInCharts n (pullAlong V
          (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) η.form) (fun _ => r)) ∧
      ∃ B : ∀ x : X.carrier, TangentSequence.HorizontalLift
          (E := X.model) (B := S.model) Q.f x,
        OrthogonalLift S X Q.f η.form B ∧ RelativelyHolomorphic S X Q.f B := by
  have : IsManifold 𝓘(ℝ,V) ∞ Y := realManifold F
  obtain ⟨_,_,AK,hB,_,hker,_⟩ := i.horizontalConnection hs
  have h : HorizontalInIntersection i AK := by
    intro p v hv
    have h0 := hB p v
    rw [hv,map_zero] at h0
    exact ((hker p (i.di p v)).mp h0).2
  obtain ⟨M,hM,_,hsc⟩ := albaneseHamiltonianData i.hom κ hκ A he hk ho hA
  obtain ⟨η,hη,_,hf,hB⟩ := couplingFiberIsometries (Y := F) Q i hs AK h M n
    (fun _ => r) ((hsc _).mpr hc)
  refine ⟨η,?_,hf.cscK,hB⟩
  intro p
  have hq : pullAlong V (fun y : Y => Q.q (i.inc p,y)) η.form = M.form := hη.frame p
  exact hq.symm ▸ hM

end ReducedForms

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
