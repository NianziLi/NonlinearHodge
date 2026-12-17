import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedLieAtlas
import ComplexFiberBundle.Geometry.KahlerFibrations.FullStabilizerHamiltonian
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKIdentityOrbit
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedCoupling

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open MeasureTheory
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

/-- Properties of the full group and its metric stabilizer. The last
implication records separately the role of global cscK uniqueness. -/
def PolarizedGeometry (A : PolarizedAction L (complexFrame G)) (om : Forms n Y) : Prop :=
  letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let K := polarizedStabilizer A om
  IsConnectedCompactForm (identityManifold G) (identityIntersection G K) ∧
  (∀ k : K, k ∈ connectedComponent (1 : K) ↔
    (k : G.carrier) ∈ connectedComponent (1 : G.carrier)) ∧
  Reductive.TorusPresentation G (connectedComponent (1 : G.carrier)) ∧
  (IsReductiveComplexGroup G ↔ Reductive.FiniteComponentGroup G) ∧
  ((∀ g : G.carrier, CscKLinked L om (pull (A.act g) om)) →
    IsReductiveComplexGroup G ∧ IsMaximalCompact K) ∧
  letI : MulAction G.carrier Y :=
    { smul := fun g y => (A.act g).e y, one_smul := A.one, mul_smul := A.mul }
  IsCompact (K : Set G.carrier) ∧
  ∃ (D : Submodule ℝ G.model) (_ : ChartedSpace D K) (_ : LieGroup 𝓘(ℝ,D) ∞ K),
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G.model) ∞ K.subtype ∧
    Function.Bijective (fun z : D × D =>
      tangentD ℝ D G.model (fun j => K.subtype j) 1 z.1 +
      Complex.I • tangentD ℝ D G.model (fun j => K.subtype j) 1 z.2) ∧
    ∃ M : HamiltonianData (K := D) K.subtype (Coord n) Y,
      Represents M.form om ∧
      (∀ y : Y, ∀ a : D, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
      (∀ (k : K) (y : Y) (ξ : D),
        M.moment ((A.act k.val).e y) ξ =
          M.moment y (tangentD ℝ D D (fun h : K => k⁻¹ * h * k) 1 ξ)) ∧
      ∀ (y : Y) (ξ : D) (w : Coord n),
        tangentD ℝ (Coord n) ℝ (fun z => M.moment z ξ) y w =
          M.form y (tangentD ℝ D (Coord n) (fun k : K => (A.act k.val).e y) 1 ξ) w

/-- Starting only with a compact complex manifold, a holomorphic line
bundle and a cscK form in its Chern class, construct the group and the
Hamiltonian action of the full metric stabilizer. -/
theorem polarizedGeometry (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier)
      (A : PolarizedAction L (complexFrame G))
      (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ (∀ g, A.act g = (e g).val) ∧ PolarizedGeometry A om := by
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let := actionTopology (evalGroup (polarizedGroup L))
  obtain ⟨G,r,l,A,e,he,hg⟩ := polarizedGroupPresentation L
  obtain ⟨hr,hk,_⟩ := polarizedIdentityRealForm A ho hL hc
  obtain ⟨ht,hf,_⟩ := polarizedGroupReductivity A ho hL hc
  exact ⟨G,r,l,A,e,he,hg,hr,hk,ht,hf,reductivity_of_cscKFamilies A ho hL hc,
    fullStabilizerHamiltonian A ho hL hc⟩

namespace SmoothProducts

variable {S X : ComplexManifold.{0}} {κ : Type*} {H : TotalLineAtlas X κ}
  {f : X.carrier → S.carrier} {D : SmoothProducts H L f}

local notation "C" => complexFrame G

/-- In corrected holomorphic coordinates, the input metric is pulled
back by the correcting group elements. The same isometric frames work
for that metric and the coupling constructed on X. -/
def Coupled (A : PolarizedAction L C) {D : SmoothProducts H L f}
    (m : D.Metric) (s₀ : S.carrier) (c : ℝ) : Prop :=
  letI : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  ∃ (P : PolarizedProducts H L f) (g : S.carrier → S.carrier → G.carrier)
      (m' : RelativeMetric S.model L P.atlas),
    (∀ i, P.U i ⊆ D.U i ∧ g i i = 1 ∧
      ∀ s ∈ P.U i, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ (g i) s ∧
        ∀ y, P.j i s y = D.j i s ((A.act (g i s)).e y)) ∧
    (∀ i s, m'.form i s = pull (A.act (g i s)) (m.form i s)) ∧
    IsCoupled (S := S) (X := X) A m' (m.form s₀ s₀) c

/-- No Lie presentation of the polarized group, holomorphic dependence
of the product charts on the base, smooth variation of line lifts,
or uniqueness across different cscK families is an input. -/
theorem polarizedFibration [PreconnectedSpace S.carrier]
    (m : D.Metric) (s₀ : S.carrier) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier)
      (A : PolarizedAction L (complexFrame G))
      (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ (∀ g, A.act g = (e g).val) ∧
        PolarizedGeometry A (m.form s₀ s₀) ∧
        ∃ c : ℝ, (∀ b : Patch n Y, ∀ x ∈ b.dom,
          CscK.scalar (m.form s₀ s₀ b) x = c) ∧ Coupled A m s₀ c := by
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let := actionTopology (evalGroup (polarizedGroup L))
  have h := m.family s₀
  have ho := h.kahler s₀ (D.cover _)
  have hL := h.polarized s₀ (D.cover _)
  have hs := h.scalar_eq s₀ (D.cover _)
  obtain ⟨G,r,l,A,e,he,hg,hG⟩ := polarizedGeometry ho hL hs
  obtain ⟨c,hc⟩ := hs
  obtain ⟨P,g,m',hP,hm,ha⟩ := smoothPolarizedConverse A m s₀
  exact ⟨G,r,l,A,e,he,hg,hG,c,hc,P,g,m',hP,hm,ha.coupled ho hL hc⟩

end SmoothProducts

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
