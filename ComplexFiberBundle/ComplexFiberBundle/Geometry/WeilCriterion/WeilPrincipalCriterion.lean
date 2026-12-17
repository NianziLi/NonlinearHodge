import ComplexFiberBundle.Geometry.WeilCriterion.WeilCharacterDetectors
import ComplexFiberBundle.Geometry.WeilCriterion.WeilDetectedForms
import ComplexFiberBundle.Geometry.WeilCriterion.CharacterComparison
import ComplexFiberBundle.Geometry.WeilCriterion.GoodDiscs
import ComplexFiberBundle.Geometry.WeilCriterion.PrincipalCharacteristic

noncomputable section
open Set Function Topology TopologicalSpace ContinuousMonoidHom
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.FlatCharts
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching
namespace ComplexFiberBundle.Geometry.WeilCriterion

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "IG(" G ")" => 𝓘(ℂ, ComplexManifold.model G)

local instance groupTopology (G : ComplexManifold) [Group G.carrier]
    [LieGroup IG(G) ⊤ G.carrier] : IsTopologicalGroup G.carrier :=
  topologicalGroup_of_lieGroup IG(G) ∞

variable {G B Total : ComplexManifold} [Group G.carrier] [LieGroup IG(G) ⊤ G.carrier]
    [ConnectedSpace G.carrier] [ChartedSpace ℂ B.carrier]
    [CompactSpace B.carrier] [ConnectedSpace B.carrier] [T2Space B.carrier]
    {ι : Type} [Fintype ι]
    {O : ι → Opens B.carrier} {g : ι → ι → B.carrier → G.carrier}
    {J : ι → ι → B.carrier → ℂ →L[ℂ] ℂ}
    (F : GoodDiscs O J)
    (gHol : ∀ i j, MDifferentiableOn IC IG(G) (g i j) (O i ∩ O j))
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s)

/-- The topological principal bundle for the chosen holomorphic transition functions. -/
abbrev underlyingPrincipal : FiberBundleCore ι B.carrier G.carrier :=
  CurveCover.principalCore F.covers (fun i j => (gHol i j).continuousOn) cocycle

open private surface_genus_exists from ComplexFiberBundle.Geometry.WeilCriterion.FlatCharacteristicClassIsTorsion

omit [Fintype ι] in
/-- For any base point there is a positive polygon presentation, and for any
frame above that point a clutching class. Flatness is not required. -/
theorem clutching_exists [IsManifold IC ⊤ B.carrier] (s : B.carrier) :
    ∃ (k : ℕ) (P : Presentation s k),
      ∀ v : (underlyingPrincipal F gHol cocycle).TotalSpace, v.1 = s →
        ∃ c, Characteristic (underlyingPrincipal F gHol cocycle) v P c := by
  let := NormedSpace.restrictScalars ℝ ℂ G.model
  let : LocallyPathConnectedSpace G.carrier := ChartedSpace.locallyPathConnectedSpace G.model G.carrier
  let : PathConnectedSpace G.carrier := pathConnectedSpace_iff_univ.mpr
    (isOpen_univ.isConnected_iff_isPathConnected.mp isConnected_univ)
  obtain ⟨k,hk⟩ := surface_genus_exists s
  obtain ⟨P⟩ := basedPresentation s hk
  exact ⟨k,P,principal_characteristic_exists P
    (CurveCover.principalCore_changes F.covers (fun i j => (gHol i j).continuousOn) cocycle)⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Module (MonoidAlgebra ℂ G.carrier) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P]
    {shift : ι → ι → B.carrier → ℂ → P}
    (bundle : PrincipalGeometry Total B G) (frames : bundle.FormCoordinates O g J shift)
    (law : CurveShiftLaw bundle frames F.frames)
    (adj : Remak.Bundle O G.model)
    (hadj : ∀ i j s, s ∈ O i → s ∈ O j → adj.T i j s = PrincipalGeometry.adjointTangent G (g i j s))
    {s : B.carrier} {k : ℕ} {M : Presentation s k}
    {v : (underlyingPrincipal F gHol cocycle).TotalSpace} {c : FundamentalGroup G.carrier 1}
    (hc : Characteristic (underlyingPrincipal F gHol cocycle) v M c)

include law hadj hc in
/-- Principal connection forms exist exactly when the associated adjoint
bundle has a connection and the surface clutching class is torsion.
This works with every representative of the class at every base frame. -/
theorem principal_criterion (red : IsReductiveComplexGroup G) :
    Nonempty (ConnectionForms O g J shift) ↔
      Nonempty (Remak.Forms F.frames adj) ∧ IsOfFinOrder c := by
  let := NormedSpace.restrictScalars ℝ ℂ G.model
  let : LocallyPathConnectedSpace G.carrier := ChartedSpace.locallyPathConnectedSpace G.model G.carrier
  obtain ⟨r,χ,hχ,sep,L,grp,top,tg,sim,p,cover,onto,wind⟩ := CentralProduct.detectors G red
  refine (forms_iff_detected bundle frames F.frames gHol law adj hadj red χ hχ sep).trans
    (and_congr Iff.rfl (Iff.trans (forall_congr' ?_) (wind c).symm))
  intro l
  have cont := fun i j => (gHol i j).continuousOn
  let A := F.lifts p cover onto cont cocycle
  let logs := A.characterLogs cover (χ l) (characterTransition_hol gHol (χ l) (hχ l))
  have loglaw := character_isLogShift bundle frames F.frames gHol (χ l) (hχ l) law logs
    (fun _ _ _ => rfl)
  have hodge := hodgeDiscProjection F.frames F.covers F.discs F.pair
  exact (logs.forms_iff_chernExact F.frames F.discs F.pair hodge loglaw).trans
    (CurveCover.chernExact_iff_winding F.covers cont cocycle F.frames F.doubles
      p cover onto (χ l) logs (fun _ _ _ => rfl) hc)

end ComplexFiberBundle.Geometry.WeilCriterion
end
