import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseCoupling
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseHarmonicFamily
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep PrincipalTotal evaluateP)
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

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
 

local notation "V" => Coord n
local notation "F" => fiberManifold n Y

variable [CompactSpace Y] [ConnectedSpace Y]
    (S H : ComplexManifold.{0}) [Group H.carrier]
    [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier] [ConnectedSpace H.carrier]
    [MulAction H.carrier Y]
    {Γ D : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace D] [MulAction Γ D]
    (ρ : Γ →* H.carrier) (π : D → S.carrier) (inv : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (cover : IsCoveringMap π ∧ Function.Surjective π)
    (B : DeckAtlas π inv)


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
local notation "P₀" => flatPrincipal S H ρ π inv (IsCoveringMap.continuous (And.left cover)) B
local notation "Pφ" => flatPrincipalAtlas S H ρ π inv (IsCoveringMap.continuous (And.left cover)) B

open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

omit [IsTopologicalGroup G.carrier] in
/-- Pass from the harmonic reduction to an actual global two-form on
the associated suspension with the specified vertical tensor. -/
theorem albaneseFormOfHarmonic
    (hj : MDifferentiable ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V)
      (fun z : H.carrier × Y => z.1 • z.2))
    (A : Action n Y (complexFrame G)) (ho : Kahler om)
    (hA : ∀ X, A.rho X ∈ albaneseFields n Y) (r : ℝ)
    (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (om c) x = r)
    (j : H.carrier →* G.carrier)
    (hs : ContMDiff 𝓘(ℝ,H.model) 𝓘(ℝ,G.model) ∞ (fun g => j g))
    (hm : ∀ g y, (A.act (j g)).e y = g • y)
    (K : Subgroup H.carrier) (hH : IsComplexReductive H.model H.carrier)
    (hK : CompactRealFormVelocity H K) (hk : ∀ k : K, pull (A.act (j k.val)) om = om)
    (w : S.carrier → Form S.model)
    (h : D → H.carrier ⧸ K) (hh : harmonicOnQuotient S H π w K h)
    (R : Set (P₀).carrier) (hR : ∀ d g, pRep ρ d g ∈ R ↔ h d = QuotientGroup.mk g)
    (θ : Y → Form V) (hθ : Represents θ om) (u : D → Y → Form V)
    (hu : ∀ d g, h d = QuotientGroup.mk g → u d = pullTwo θ (fun y : Y => g⁻¹ • y)) :
    GlobalCscKForm S H ρ π inv cover B hj u r := by
  let X := flatAssociated S H F ρ π inv cover.1.continuous B hj
  let Q := flatAssociatedQuotient S H F ρ π inv cover.1.continuous B hj
  have : FiniteDimensional ℝ H.model := FiniteDimensional.trans ℝ ℂ H.model
  have : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  obtain ⟨E,a,b,c,m,i,hinc,hhom,hsp⟩ :=
    harmonicFlatReduction S H ρ π inv cover B K hH hK w h hh R hR
  have he (k : K) (y : Y) : (A.act ((j.comp K.subtype) k)).e y = i.hom k • y := by
    rw [hhom]
    exact hm _ _
  have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H.model) ∞ K.subtype := by
    rw [← hhom]
    exact i.homSmooth
  let _ : SecondCountableTopology K :=
    inferInstanceAs (SecondCountableTopology ↥(K : Set H.carrier))
  obtain ⟨η,hη,hf,hg⟩ := albaneseCoupling (S := S) (H := H) (P := P₀) (X := X)
    A ho hA r hc Q i hsp (j.comp K.subtype) (hs.comp hi) he hk
  refine ⟨η,?_,hf,hg⟩
  intro d
  obtain ⟨g,eg⟩ := QuotientGroup.mk_surjective (h d)
  let z : R := ⟨pRep ρ d g,(hR _ _).mpr eg.symm⟩
  let q : Y → X.carrier := fun y => Q.q (i.inc z,y)
  have hq : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,X.model) q :=
    Q.holQ.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  let β := A.act (j g⁻¹)
  have e : q ∘ β.e = (fun y : Y => xRep ρ d y : Y → X.carrier) := by
    funext y
    dsimp only [Function.comp_apply,q,β]
    rw [hinc,hm]
    change xRep ρ d (g • (g⁻¹ • y)) = xRep ρ d y
    rw [smul_inv_smul]
  have hb : (⇑β.e : Y → Y) = fun y : Y => g⁻¹ • y := funext (hm _)
  rw [hu d g eg.symm,← hb]
  exact flatFramePullback (X := X) _ η.form hθ β q hq e (hη z)

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
