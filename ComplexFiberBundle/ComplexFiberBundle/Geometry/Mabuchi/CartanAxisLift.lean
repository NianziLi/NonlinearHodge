import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseOrbitMoments
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {P : LieChart J E}


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
  {a : AlbaneseMap n Y V T}
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives



open MeasureTheory InducedOrbit PotentialConnection
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

/-- Every Hamiltonian field is the restriction of an actual stabilizer
velocity, in the inverse-action convention of the orbit. -/
def RealizesHamiltonians (W : HolAction P n Y) (om : Forms n Y) : Prop :=
  ∀ U : hamiltonians om, ∃ ξ : P.lie (W.stabilizer om),
    ∀ p : Patch n Y, ∀ x ∈ p.dom, W.field p ξ.val x = patchField U.val p x

variable [IsTopologicalGroup G.carrier] {Q : LieChart G.carrier G.model}

open private realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

/-- Transfer the inverse exponential to the chosen real Lie chart and
differentiate point evaluations of its action. -/
theorem velocityInOrbitChart
    (hp : Q.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier)
    (W : HolAction Q n Y)
    (c : ExpChart G.carrier G.model)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (X : G.model) (hX : ∀ t : ℝ, (c.exp (t • X))⁻¹ ∈ W.stabilizer om)
    (F : HolFlow n Y) (hF : ∀ t, F.φ t = W.back ((c.exp (t • X))⁻¹)) :
    ∃ ξ : Q.lie (W.stabilizer om),
      ∀ p : Patch n Y, ∀ x ∈ p.dom, W.field p ξ.val x = F.W p x := by
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := realLie G
  let γ := fun t : ℝ => (c.exp (t • X))⁻¹
  have h0 : γ 0 = 1 := by simp only [γ,zero_smul,c.exp_zero,inv_one]
  have he : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ c.exp := by
    intro x
    exact Submersion.smoothAt_of_holomorphicCoordinate isOpen_univ
      (fun y _ => hol y) x (mem_univ x)
  have line : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,G.model) ∞ (fun t : ℝ => t • X) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,G.model) ∞ γ := (he.comp line).inv
  have hq : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ Q.e (γ 0) := by
    rw [h0]
    exact contMDiffAt_of_mem_maximalAtlas hp Q.one_mem
  have hd : ContDiffAt ℝ ∞ (Q.e ∘ γ) 0 :=
    contMDiffAt_iff_contDiffAt.mp (hq.comp 0 (hγ 0))
  let v := deriv (Q.e ∘ γ) 0
  have hc : Q.Curve γ v := ⟨h0,hγ.continuous.continuousAt,
    (hd.differentiableAt (by simp)).hasDerivAt⟩
  refine ⟨⟨v,γ,hc,Eventually.of_forall hX⟩,?_⟩
  intro p x hx
  apply (patchVelocity W hc p x hx).unique
  apply (motion_derivative F p hx).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change reader p ((W.back (γ t)).e (p.param x)) = reader p ((F.φ t).e (p.param x))
    rw [hF]

variable [ConnectedSpace Y]

theorem realizesAlbanese (A : Action n Y (complexFrame G)) (hA : PresentsKernel a A)
    (ho : Kahler om)
    (hp : Q.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier)
    (W : HolAction Q n Y) (hw : ∀ g, W.back g = A.act g⁻¹) :
    RealizesHamiltonians W om := by
  intro U
  obtain ⟨c,hd,hol,_,_⟩ := generalExponentialChart G.model G.carrier
  obtain ⟨X,hX,hU⟩ := liftHamiltonian A hA ho c hd hol U
  obtain ⟨F,hφ,hF⟩ := action_flow A c hd hol X
  have hb (t : ℝ) : W.back ((c.exp (t • X))⁻¹) = A.act (c.exp (t • X)) := by
    rw [hw,inv_inv]
  have hm (t : ℝ) : (c.exp (t • X))⁻¹ ∈ W.stabilizer om := by
    change pull (W.back _) om = om
    rw [hb]
    exact hX t
  obtain ⟨ξ,hξ⟩ := velocityInOrbitChart hp W c hol X hm F (fun t => by rw [hφ,hb])
  rw [hF,hU] at hξ
  exact ⟨ξ,hξ⟩

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  [IsTopologicalGroup G.carrier] {Q : LieChart G.carrier G.model}
  {ι : Type*} {L : LineAtlas n Y ι}
open private action_flow from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedExponentialFixedPoint

theorem realizesPolarized [ConnectedSpace Y] (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hp : Q.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier)
    (W : HolAction Q n Y) (hw : ∀ g, W.back g = A.act g⁻¹) :
    Albanese.RealizesHamiltonians W om := by
  intro U
  obtain ⟨c,hd,hol,_,_⟩ := generalExponentialChart G.model G.carrier
  obtain ⟨B,hB,hk⟩ := (polarizedKillingPotentials ho hL).2.1 U.val |>.mp U.property
  obtain ⟨X,hX,hU⟩ := recoverStabilizer A ho hL c hd hol (b := B.φ) B.zero
    (fun y => (B.continuous_curve y).continuousWithinAt)
    (fun t _ => hk t) B.W (fun p _ hx => (motion_derivative B p hx).hasDerivWithinAt)
  have he : A.rho X = U.val := patch_ext fun p x hx => (hU p x hx).trans (hB p x hx)
  obtain ⟨F,hφ,hF⟩ := action_flow A c hd hol X
  have hb (t : ℝ) : W.back ((c.exp (t • X))⁻¹) = A.act (c.exp (t • X)) := by
    rw [hw,inv_inv]
  have hm (t : ℝ) : (c.exp (t • X))⁻¹ ∈ W.stabilizer om := by
    change pull (W.back _) om = om
    rw [hb]
    exact hX t
  obtain ⟨ξ,hξ⟩ := Albanese.velocityInOrbitChart hp W c hol X hm F (fun t => by rw [hφ,hb])
  rw [hF,he] at hξ
  exact ⟨ξ,hξ⟩

open private componentChart from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedGroupReductivity

/-- The orbit of the polarized group uses its identity component. The
ambient Hamiltonian exponential lies in that component, so it gives the
same velocity after restricting the group chart. -/
theorem realizesPolarizedIdentity [ConnectedSpace Y] (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    {P : LieChart (identityManifold G).carrier G.model}
    (hp : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier)
    (W : HolAction P n Y) (hw : ∀ g, W.back g = A.act (Subtype.val g)⁻¹) :
    Albanese.RealizesHamiltonians W om := by
  intro U
  obtain ⟨c,hd,hol,_,_⟩ := generalExponentialChart G.model G.carrier
  obtain ⟨B,hB,hk⟩ := (polarizedKillingPotentials ho hL).2.1 U.val |>.mp U.property
  obtain ⟨X,hX,hU⟩ := recoverStabilizer A ho hL c hd hol (b := B.φ) B.zero
    (fun y => (B.continuous_curve y).continuousWithinAt)
    (fun t _ => hk t) B.W (fun p _ hx => (motion_derivative B p hx).hasDerivWithinAt)
  have he : A.rho X = U.val := patch_ext fun p x hx => (hU p x hx).trans (hB p x hx)
  obtain ⟨F,hφ,hF⟩ := action_flow A c hd hol X
  let q := componentChart G c hol
  have hq : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) q.exp :=
    identity_mdifferentiable G hol
  have hb (t : ℝ) : W.back ((q.exp (t • X))⁻¹) = A.act (c.exp (t • X)) := by
    rw [hw]
    change A.act ((c.exp (t • X))⁻¹)⁻¹ = _
    rw [inv_inv]
  have hm (t : ℝ) : (q.exp (t • X))⁻¹ ∈ W.stabilizer om := by
    change pull (W.back _) om = om
    rw [hb]
    exact hX t
  obtain ⟨ξ,hξ⟩ := Albanese.velocityInOrbitChart (G := identityManifold G) hp W q hq X hm F
    (fun t => (congrFun hφ t).trans (hb t).symm)
  rw [hF,he] at hξ
  exact ⟨ξ,hξ⟩
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
