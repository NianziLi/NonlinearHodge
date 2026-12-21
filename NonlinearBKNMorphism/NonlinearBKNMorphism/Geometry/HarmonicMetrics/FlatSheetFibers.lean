import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticSimpsonData

noncomputable section
open Set Filter
open scoped Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexFiberBundle.Geometry.HarmonicMetrics.Siu (LiftGerm existsLiftGerm)
open ComplexFiberBundle.Geometry.HarmonicMetrics.AdmissibleCategory (bracket_injective)
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation)

theorem bracket_deck (γ : B.Loops) (a : B.Paths) (y : X.Y.carrier) :
    let _ := B.pathAction
    let _ := X.analyticAction p
    X.bracket (B.toPaths.symm (γ • a)) (X.analyticMonodromy p γ • y) =
      X.bracket (B.toPaths.symm a) y := by
  intro _ _
  rw [X.analyticTranslation p γ y]
  exact (Quot.sound (r := X.diagonal) (a := (B.toPaths.symm a,y))
    (b := (B.toPaths.symm (γ • a),X.act (X.ρ (B.basedAut γ)) y)) ⟨B.basedAut γ,rfl⟩).symm

/-- Any fixed lift at the base point parametrizes the entire fiber,
with a unique coordinate for each point of that fiber. -/
theorem bracket_exists (a : B.Paths) (t : X.Total) (h : (X.projection t).as = a.point) :
    ∃! y, X.bracket (B.toPaths.symm a) y = t := by
  let _ := B.pathAction
  induction t using Quot.inductionOn with
  | h z =>
    obtain ⟨b,y⟩ := z
    obtain ⟨γ,hγ,_⟩ := B.pathDeck.1.2 (B.toPaths b) a h.symm
    let z := X.act (X.ρ (B.basedAut γ)) y
    have he : X.bracket (B.toPaths.symm a) z = X.bracket b y := by
      apply Eq.symm
      apply Quot.sound
      refine ⟨B.basedAut γ,?_⟩
      exact Prod.ext (congrArg B.toPaths.symm hγ.symm) rfl
    exact ⟨z,he,fun w hw => bracket_injective X _ (hw.trans he.symm)⟩

def sheetEquiv (a : B.Paths) :
    X.Y.carrier ≃ {t : X.Total // (X.projection t).as = a.point} :=
  Equiv.ofBijective (fun y => ⟨X.bracket (B.toPaths.symm a) y,rfl⟩)
    ⟨fun _ _ h => bracket_injective X _ (congrArg Subtype.val h),by
      rintro ⟨t,ht⟩
      obtain ⟨y,hy,_⟩ := X.bracket_exists a t ht
      exact ⟨y,Subtype.ext hy⟩⟩

theorem bracket_lift {b : B.S.carrier} {x : B.S.model} {τ : B.S.model → B.Paths}
    (ht : LiftGerm Total.point b x τ) (t : X.Total) :
    (X.projection t).as = (chartAt B.S.model b).symm x ↔
    ∃! y, X.bracket (B.toPaths.symm (τ x)) y = t := by
  constructor
  · exact fun h => X.bracket_exists _ _ (h.trans ht.self_of_nhds.2.symm)
  · rintro ⟨y,rfl,_⟩
    exact ht.self_of_nhds.2

theorem sheetCover (t : X.Total) :
    ∃ (b : B.S.carrier) (x : B.S.model) (τ : B.S.model → B.Paths),
      x ∈ (chartAt B.S.model b).target ∧ LiftGerm Total.point b x τ ∧
      ∃! y, X.bracket (B.toPaths.symm (τ x)) y = t := by
  let b := (X.projection t).as
  have hx := mem_chart_source B.S.model b
  have hz := (chartAt B.S.model b).map_source hx
  obtain ⟨τ,hτ⟩ := existsLiftGerm B.pathCover.1 B.pathCover.2 b hz
  exact ⟨b,_,τ,hz,hτ,(X.bracket_lift hτ t).mp ((chartAt B.S.model b).left_inv hx).symm⟩

theorem sheetOverlap {b c : B.S.carrier} {x : B.S.model} {τ σ : B.S.model → B.Paths}
    (hx : x ∈ (chartAt B.S.model b).target)
    (hc : (chartAt B.S.model b).symm x ∈ (chartAt B.S.model c).source)
    (ht : LiftGerm Total.point b x τ)
    (hs : LiftGerm Total.point c (transition b c x) σ) :
    let _ := B.pathAction
    let _ := X.analyticAction p
    ∃! γ : B.Loops, ∀ᶠ w in 𝓝 x,
      τ w = γ • σ (transition b c w) ∧
      ∀ y, X.bracket (B.toPaths.symm (τ w)) (X.analyticMonodromy p γ • y) =
        X.bracket (B.toPaths.symm (σ (transition b c w))) y := by
  let _ := B.pathAction
  let _ := B.pathAction_continuous
  let _ := X.analyticAction p
  let f := transition (E := B.S.model) b c
  have hf : ContinuousAt f x :=
    ((chartAt B.S.model c).continuousAt hc).comp ((chartAt B.S.model b).continuousAt_symm hx)
  have heq : (τ x).point = (σ (f x)).point := by
    rw [ht.self_of_nhds.2,show (σ (f x)).point = _ from hs.self_of_nhds.2]
    exact ((chartAt B.S.model c).left_inv hc).symm
  obtain ⟨γ,hγ,hu⟩ := B.pathDeck.1.2 _ _ heq
  refine ⟨γ,?_,fun δ hδ => hu δ hδ.self_of_nhds.1.symm⟩
  obtain ⟨U,hU,hd,hinj⟩ := B.pathCover.1.isLocalHomeomorph.isLocallyInjective (τ x)
  have hg : ContinuousAt (fun w => γ • σ (f w)) x :=
    (hs.self_of_nhds.1.comp hf).const_smul γ
  have hγ' : γ • σ (f x) ∈ U := hγ.symm ▸ hd
  filter_upwards [ht,hf.eventually hs,
    ((chartAt B.S.model b).continuousAt_symm hx).eventually
      ((chartAt B.S.model c).open_source.eventually_mem hc),
    ht.self_of_nhds.1.eventually (hU.eventually_mem hd),
    hg.eventually (hU.eventually_mem hγ')] with w hw hs' hw' h₁ h₂
  have edge : τ w = γ • σ (transition b c w) := by
    refine hinj h₁ h₂ ?_
    rw [B.pathDeck.1.1,hw.2,hs'.2]
    exact ((chartAt B.S.model c).left_inv hw').symm
  refine ⟨edge,fun y => ?_⟩
  rw [edge]
  exact X.bracket_deck p γ _ _

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
end
