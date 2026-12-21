import NonlinearBKNMorphism.Geometry.HarmonicMetrics.IntegrableOperatorCategory
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FlatSheetFibers

/-! Extract harmonic reduction data and the actual unitary-frame
calculation from Proposition 5.19 on the based path covering. -/

noncomputable section
open CategoryTheory Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil transition)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
open Siu

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance (B : KahlerBase.{0}) : MulAction B.Loops B.Paths := B.pathAction

variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B)

abbrev Form (S : ComplexManifold.{0}) :=
  {w : S.carrier → Bil S.model // IsKahler w}

def stabilizer (p : X.G.AnalyticPresentation) (ωY : Form X.Y) :
    Subgroup p.G.carrier :=
  let _ := X.analyticAction p
  metricStabilizer (X.analyticHolomorphic p) ωY.val

def UnitFrame {G : ComplexManifold.{0}} [Group G.carrier] (K : Subgroup G.carrier)
    (f : B.Paths → G.carrier ⧸ K) (x : B.S.model)
    (τ : B.S.model → B.Paths) (a : B.S.model → G.carrier) : Prop :=
  (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,B.S.model) 𝓘(ℝ,G.model) ∞ a z) ∧
  ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (a z) : G.carrier ⧸ K) = f (τ z)

/-- The reduction is equivariant for the original monodromy and is
harmonic for the stated metric. Its unitary frames satisfy the full
Simpson identities and the overlap formula, even away from chart
centres. -/
structure Reduction where
  p : X.G.AnalyticPresentation
  ωS : Form B.S
  ωY : Form X.Y
  compact : IsCompact (stabilizer X p ωY : Set p.G.carrier)
  f : B.Paths → p.G.carrier ⧸ stabilizer X p ωY
  harmonic : harmonicOnQuotient B.S p.G Total.point ωS.val (stabilizer X p ωY) f
  equivariant : ∀ (γ : B.Loops) d, f (γ • d) = X.analyticMonodromy p γ • f d
  U : Submodule ℝ p.G.model
  [charts : ChartedSpace U (stabilizer X p ωY)]
  [lie : LieGroup 𝓘(ℝ,U) ∞ (stabilizer X p ωY)]
  smooth : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,p.G.model) ∞ (stabilizer X p ωY).subtype
  split : Function.Bijective (fun z : U × U =>
    differential U p.G.model (stabilizer X p ωY).subtype z.1 +
      Complex.I • differential U p.G.model (stabilizer X p ωY).subtype z.2)
  sheets : ∀ b : B.S.carrier, ∀ x ∈ (chartAt B.S.model b).target,
    ∀ τ, LiftGerm Total.point b x τ →
    let _ := X.analyticAction p
    let K := stabilizer X p ωY
    let unitary := UnitFrame (B:=B) (G:=p.G) K f
    (∃ a, unitary x τ a) ∧
    ∀ a, unitary x τ a →
      simpsonCorrespondenceAt p.G K U split B.S X.Y a x ∧
      ∀ c : B.S.carrier, (chartAt B.S.model b).symm x ∈ (chartAt B.S.model c).source →
      ∀ σ, LiftGerm Total.point c (transition b c x) σ →
      ∀ a₂, unitary (transition b c x) σ a₂ →
      ∃ γ : B.Loops,
        (∀ᶠ z in 𝓝 x, τ z = γ • σ (transition b c z)) ∧
        ∀ v, localAlpha p.G K U split a x v = localAd p.G (X.analyticMonodromy p γ)
          (localAlpha p.G K U split a₂ (transition b c x) (fderiv ℝ (transition b c) x v))

instance {X : ReductiveOfKahlerType B} (R : Reduction X) :
    ChartedSpace R.U (stabilizer X R.p R.ωY) := R.charts
instance {X : ReductiveOfKahlerType B} (R : Reduction X) :
    LieGroup 𝓘(ℝ,R.U) ∞ (stabilizer X R.p R.ωY) := R.lie

open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical flatForm principalForm)

/-- The specific quotient reduction defining the two operators is
induced by a G-harmonic fibrewise Kähler metric. In particular all
frames used in the operator formulas are unitary for that metric. -/
def FromMetric (R : Reduction X) : Prop :=
  let _ := B.connected
  let _ := B.compact
  let _ := B.pathAction_continuous
  let _ := B.pathsSimplyConnected
  let _ := R.p.connected X.connected
  let _ := X.analyticAction R.p
  let _ := X.analyticFaithful R.p
  let ρ := X.analyticMonodromy R.p
  let π : B.Paths → B.S.carrier := Total.point
  let hol := X.analyticHolomorphic R.p
  let C := fiberCoordinates ρ π B.pathCover.2 B.pathDeck.1.1 B.pathDeck.1.2 X.Y.carrier
  CompactRealFormVelocity R.p.G (stabilizer X R.p R.ωY) ∧
  ∃ ωXS : {η : FlatTotal B.Paths ρ X.Y.carrier → Bil X.Y.model //
      (∀ s : B.S.carrier, IsKahler (fun y : X.Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical B.S.model ρ π C η},
    IsGHarmonicIntrinsic B.S R.p.G X.Y hol B.s₀.as ρ π B.pathCover B.pathDeck R.ωS R.ωY ωXS ∧
    associatedSimpsonHiggsPair B.S R.p.G X.Y hol B.s₀.as ρ π B.pathCover B.pathDeck R.ωS R.ωY ωXS ∧
    (∀ (d : B.Paths) (g : R.p.G.carrier), R.f d = QuotientGroup.mk g →
      flatForm ρ C ωXS.val d = pullTwo R.ωY.val (fun y : X.Y.carrier => g⁻¹ • y)) ∧
    ∀ (d : B.Paths) (g : R.p.G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = R.ωY.val ↔ R.f d = QuotientGroup.mk g

theorem reduction_exists (p : X.G.AnalyticPresentation) (ωS : Form B.S) (ωY : Form X.Y)
    (hK : CompactRealFormVelocity p.G (stabilizer X p ωY))
    (h : X.analyticSimpsonData p ωS ωY) :
    ∃ R : Reduction X, R.ωS = ωS ∧ FromMetric X R := by
  let _ := B.connected
  let _ := B.compact
  let _ := B.pathAction_continuous
  let _ := B.pathsSimplyConnected
  let _ := p.connected X.connected
  let _ := X.analyticAction p
  let _ := X.analyticFaithful p
  obtain ⟨_,_,_,ωXS,hω,hs,_⟩ := h
  have hcert := hs
  obtain ⟨f,⟨hf,heq,hflat,hu,U,c,l,hi,hsplit,ha⟩,_⟩ := hs
  refine ⟨@Reduction.mk B X p ωS ωY hK.1 f hf heq U c l hi hsplit ?_,rfl,
    hK,ωXS,hω,hcert,hflat,hu⟩
  intro b x hx τ ht
  obtain ⟨⟨a,has,hae⟩,hlocal⟩ := (ha b x hx).2 τ ht
  refine ⟨⟨a,has,hae.mono fun _ h' => ((hu _ _).mp h').symm⟩,?_⟩
  intro a hunit
  obtain ⟨hc,ho,_⟩ := hlocal a ⟨hunit.1,hunit.2.mono fun _ h' => (hu _ _).mpr h'.symm⟩
  refine ⟨hc,?_⟩
  intro c hc σ hσ a₂ h₂
  exact ho c hc σ hσ a₂ h₂.1.self_of_nhds (h₂.2.mono fun _ h' => (hu _ _).mpr h'.symm)

end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
end
