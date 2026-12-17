import ComplexFiberBundle.Geometry.KahlerFibrations.CouplingFiberIsometries
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMomentTransfer
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedInfinitesimalAction
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionRestriction

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative hiding pullAlong
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  [IsManifold 𝓘(ℝ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}

local notation "E" => Coord n


open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter (realFrame)

variable [CompactSpace Y] [T2Space Y]
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [ChartedSpace K J]
  [LieGroup 𝓘(ℝ,K) ∞ J]
  {G : ComplexManifold.{0}} [Group G.carrier] [MulAction G.carrier Y]

/-- The normalized moment map of the polarized cscK fiber, expressed
as a smooth map to the actual dual Lie algebra of the stabilizer. -/
theorem fromCompactAction
    (κ : J →* G.carrier)
    {ρ : K →ₗ[ℝ] holFields E Y} (A : CompactAction L om (realFrame K J) ρ)
    (hact : ∀ k y, (A.act k).e y = κ k • y)
    (ho : Kahler om) (hL : InChernClass L om) :
    ∃ M : HamiltonianData (K := K) κ E Y, Represents M.form om ∧
      (∀ y : Y, ∀ a : K, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
      ∃ (μ : Y → Module.Dual ℝ (hamiltonians om)) (Z : K →ₗ[ℝ] hamiltonians om),
        NormalizedMoment om μ ∧ EquivariantMoment L om μ ∧
        (∀ a, (Z a).val = ρ a) ∧ ∀ y a, M.moment y a = μ y (Z a) := by
  obtain ⟨θ,hθ,hclosed,ht,hp⟩ := intrinsicTensor ho
  obtain ⟨_,_,_,μ,_,hn,he⟩ := polarizedKillingPotentials ho hL
  obtain ⟨Z,hZ,hconj,hρ⟩ := polarizedInfinitesimalAction A ho hL
  let M : HamiltonianData (K := K) κ E Y :=
    { form := θ
      smoothClosed := hclosed
      type11 := ht
      positive := hp
      invariant := by
        intro k y u v
        have hfun : (fun z => κ k • z) = ⇑(A.act k).e := funext fun z => (hact k z).symm
        rw [hfun,← hact]
        exact invariant_in_charts hθ (A.act k) (stabilizes A k).1 y u v
      moment := momentOn μ Z
      smoothMoment := smooth_moment Z hn
      equivariant := by
        intro k y a
        change μ (κ k • y) (Z a) = μ y (Z _)
        rw [← hact,(he (A.act k) (stabilizes A k)).2.2,hconj]
      hamiltonian := by
        intro y a w
        have hfun : (fun k => κ k • y) = (fun k => (A.act k).e y) :=
          funext fun k => (hact k y).symm
        rw [hfun]
        exact hamiltonian_of_chart_moment hθ Z hn A.act hZ y a w }
  exact ⟨M,hθ,fun y a => (hn (Z a)).2.2 y,μ,Z,hn,he,hρ,fun _ _ => rfl⟩

omit [IsTopologicalGroup J] in
/-- The Hamiltonian fiber in the associated-bundle convention comes from
the polarized action of G and its exact stabilizer, with normalized moment
on every component. No infinitesimal action or moment map is required as data. -/
theorem polarizedHamiltonianFiber [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    (κ : J →* G.carrier) (hκ : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun j => κ j))
    (hi : Function.Injective κ)
    (A : PolarizedAction L (complexFrame G))
    (hact : ∀ g y, (A.act g).e y = g • y)
    (hstab : ∀ g, pull (A.act g) om = om ↔ ∃ k, κ k = g)
    (ho : Kahler om) (hL : InChernClass L om) :
    ∃ M : HamiltonianData (K := K) κ E Y, Represents M.form om ∧
      (∀ y : Y, ∀ a : K, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
      ∀ f : Y → ℝ, ScalarInCharts n M.form f ↔
        ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = f (c.param x) := by
  let : IsTopologicalGroup J := topologicalGroup_of_lieGroup 𝓘(ℝ,K) ∞
  let B := A.compactAction κ hκ hi hstab
  obtain ⟨M,hM,hn,_⟩ := fromCompactAction κ B (fun k => hact (κ k)) ho hL
  exact ⟨M,hM,hn,scalarInCharts_iff_patches hM⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
end
