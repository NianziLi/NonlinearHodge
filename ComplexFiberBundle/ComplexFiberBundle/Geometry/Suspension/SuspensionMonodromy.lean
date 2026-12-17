import ComplexFiberBundle.Geometry.Suspension.SuspensionConnection
import ComplexFiberBundle.Geometry.FlatBundles.MonodromyAtlasIndependence

/-! # The monodromy of the actual differential suspension -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Set Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u

section OverlapComparison
variable {B ι : Type u} [TopologicalSpace B] (Y : ComplexManifold.{u})
  (P Q : FiberBundleCore ι B Y.carrier)
  (flatP : Flat P) (flatQ : Flat Q)
  (op : ∀ i, P.baseSet i = Q.baseSet i)
  (indexEq : ∀ b, P.indexAt b = Q.indexAt b)
  (changeEq : ∀ i j b, b ∈ P.baseSet i → b ∈ P.baseSet j →
    P.coordChange i j b = Q.coordChange i j b)

include op indexEq changeEq in
/-- Continuation uses only the actual overlap transitions and ignores
the choice of their extensions outside the overlap. -/
theorem continuedValue_eq_of_same_overlaps {b c : B} (γ : Path b c) (y : Y.carrier) :
    continuedValue Y P flatP γ 1 y = continuedValue Y Q flatQ γ 1 y := by
  obtain ⟨v,hv0,mono,⟨N,hN⟩,each⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (P.isOpen_baseSet i).preimage γ.continuous)
    (fun t _ => mem_iUnion.mpr ⟨P.indexAt (γ t), P.mem_baseSet_at _⟩)
  have step (n : ℕ) : continuedValue Y P flatP γ (v n) y = continuedValue Y Q flatQ γ (v n) y := by
    induction n with
    | zero => rw [hv0,continuedValue_zero,continuedValue_zero]
    | succ n ih =>
      obtain ⟨i,hi⟩ := each n
      let t := v n
      let w := v (n+1)
      have tw : t ≤ w := mono n.le_succ
      have left : γ t ∈ P.baseSet i := hi ⟨le_rfl,tw⟩
      have right : γ w ∈ P.baseSet i := hi ⟨tw,le_rfl⟩
      have hq : Icc t w ⊆ γ ⁻¹' Q.baseSet i := fun z hz => op i ▸ hi hz
      change continuedValue Y P flatP γ w y = continuedValue Y Q flatQ γ w y
      rw [continued_segment Y P flatP γ i tw hi,continued_segment Y Q flatQ γ i tw hq,
        changeEq _ _ _ right (P.mem_baseSet_at _),changeEq _ _ _ (P.mem_baseSet_at _) left,
        indexEq (γ t),indexEq (γ w)]
      exact congrArg (fun z => Q.coordChange i (Q.indexAt (γ w)) (γ w)
        (Q.coordChange (Q.indexAt (γ t)) i (γ t) z)) ih
  simpa only [hN N le_rfl] using step N

variable (holP : FiberHolomorphic Y P) (holQ : FiberHolomorphic Y Q)

/-- The coordinate identity on each fiber gives a natural isomorphism
when the atlas overlaps agree. -/
def transportIsoOfSameOverlaps :
    atlasTransport Y P flatP holP ≅ atlasTransport Y Q flatQ holQ :=
  NatIso.ofComponents (fun _ => Iso.refl Y) (by
    intro b c a
    induction a using Quotient.inductionOn with
    | h γ =>
      apply ComplexManifold.HolomorphicMap.ext
      intro y
      exact continuedValue_eq_of_same_overlaps Y P Q flatP flatQ op indexEq changeEq γ y)

end OverlapComparison

end NonlinearHodge.PaperGeometry.FlatCharts

namespace NonlinearHodge.PaperGeometry.Suspension.DeckAtlas

open FlatCharts

universe u

variable {B : ComplexManifold.{u}} {E Γ : Type u} [TopologicalSpace E] [Group Γ]
  [MulAction Γ E] [ContinuousConstSMul Γ E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  {p : E → B.carrier} {inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e}
  (D : DeckAtlas p inv) (cover : IsCoveringMap p)
  (ρ : Action ComplexManifold.{u} Γ) [Nonempty ρ.V.carrier]

local instance : MulAction Γ ρ.V.carrier := actionOnPoints ρ
local instance : ContinuousConstSMul Γ ρ.V.carrier :=
  ⟨fun a => (ρ.ρ a).asHom.holomorphic.continuous⟩

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [Nonempty ρ.V.carrier] in
/-- The deck action is analytic by finite-dimensional holomorphic regularity. -/
theorem action_analytic (a : Γ) :
    ContMDiff 𝓘(ℂ,ρ.V.model) 𝓘(ℂ,ρ.V.model) ⊤ (fun y : ρ.V.carrier => a • y) := by
  letI := NormedSpace.restrictScalars ℝ ℂ ρ.V.model
  apply (ρ.ρ a).asHom.contMDiff_of_open_regularity
  intro W g hW hg
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd hW hg).contDiffOn hW.uniqueDiffOn

local notation "actRegular" => action_analytic ρ
local notation "P" => D.suspensionHorizontalProducts (Y := ρ.V) cover.continuous actRegular
local notation "Q" => D.suspensionAtlasBundle ρ

omit [ContinuousConstSMul Γ E] in
private theorem same_coordinates (i j b : B.carrier) (hi : b ∈ D.domain i) (hj : b ∈ D.domain j) :
    (P).core.coordChange i j b = (Q).core.coordChange i j b := by
  funext y
  let e := trivialization (Y := ρ.V.carrier) p inv
    (D.chart i) cover.continuous (D.domain i).isOpen ⟨i,D.mem i⟩
  let d := trivialization (Y := ρ.V.carrier) p inv
    (D.chart j) cover.continuous (D.domain j).isOpen ⟨j,D.mem j⟩
  have h : e.coordChange d b y = (d (e.toOpenPartialHomeomorph.symm (b,y))).2 := rfl
  have hd := congrArg Prod.snd (changeChart_apply p inv (D.chart j) (D.chart i) cover.continuous
    ⟨j,D.mem j⟩ ⟨i,D.mem i⟩ ⟨b,hj,hi⟩ y)
  have equal : deckTransition p inv (D.chart j) (D.chart i) ⟨b,hj,hi⟩ = D.change i j b := by
    let z := D.unitPoint i b hi
    have hz : p z ∈ D.domain j := (D.unitPoint_base i b hi).symm ▸ hj
    rw [D.change_on i j b hi]
    exact (D.sheet_on j z hz).symm
  change e.coordChange d b y = (ρ.ρ (D.change i j b)⁻¹).asHom.toFun y
  rw [h,← equal]
  exact hd

/-- The differential suspension has the prescribed monodromy, expressed
in its deck frames and independent of auxiliary first-integral charts. -/
def suspensionTransportIso
    (frame : (s : B.carrier) → CoverFiber p s)
    (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
    (transitive : ∀ s (c : CoverFiber p s), ∃ a : Γ, a • (frame s).val = c.val) :
    representedTransport cover inv frame free transitive ρ ≅
      (D.completeSuspension (Y := ρ.V) cover.continuous hol).horizontalProducts.atlasBundle.transport :=
  D.suspensionCoreComparison ρ cover frame free transitive ≪≫
    (transportIsoOfSameOverlaps ρ.V (P).core (Q).core (P).flat (Q).flat
      (fun _ => rfl) (fun _ => rfl) (D.same_coordinates cover ρ) (P).fiberHolomorphic (Q).hol).symm ≪≫
    (P).transportIsoOfSameSplitting (D.completeSuspension (Y := ρ.V) cover.continuous hol).horizontalProducts

end NonlinearHodge.PaperGeometry.Suspension.DeckAtlas
