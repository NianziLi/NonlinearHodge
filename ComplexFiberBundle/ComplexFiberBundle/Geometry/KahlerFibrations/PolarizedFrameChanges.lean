import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameAction
import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameChange

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G S X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {f : X.carrier → S.carrier} {U : FrameAtlas (evalGroup (polarizedGroup L)) f}

local notation "Z" => Coord n

/-- Equality with the actual locus of isometric polarized frames. -/
def IsometricFrame (m : RelativeMetric S.model L U) (η : Forms n Y)
    (s : S.carrier) (p : Y → X.carrier) : Prop :=
  ∃ j, s ∈ U.U j ∧ ∃ g : polarizedGroup L,
    (∀ y, p y = U.j j s (evalGroup _ g y)) ∧ pull g.val (m.form j s) = η

omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] in
private theorem forgetFrames
    (h : RegularFrames ℂ S.model X.model Z U) :
    RegularFrames ℝ S.model X.model Z U := by
  refine ⟨fun x => ?_,?_,fun i x hx => ?_⟩
  · have t := h.1 x
    rw [contMDiffAt_iff] at t ⊢
    exact ⟨t.1,t.2.restrict_scalars ℝ⟩
  · intro i s hs y
    let : ChartedSpace (S.model × Z) (S.carrier × Y) := prodChartedSpace S.model S.carrier Z Y
    have t := h.2.1 i s hs y
    rw [← modelWithCornersSelf_prod] at t ⊢
    rw [contMDiffAt_iff] at t ⊢
    exact ⟨t.1,t.2.restrict_scalars ℝ⟩
  · have t := h.2.2 i x hx
    rw [contMDiffAt_iff] at t ⊢
    exact ⟨t.1,t.2.restrict_scalars ℝ⟩

theorem polarizedChanges
    (A : PolarizedAction L (complexFrame G))
    (h : RegularFrames ℂ S.model X.model Z U)
    (m : RelativeMetric S.model L U) (s₀ : S.carrier)
    (href : ∀ i : S.carrier, ∃ s, i ∈ connectedComponent s ∧
      Matches L (m.form s₀ s₀) (m.form s s)) :
    let η := m.form s₀ s₀
    let K := polarizedStabilizer A η
    IsCompact (K : Set G.carrier) ∧
    ∃ (E : Submodule ℝ G.model) (_ : ChartedSpace E K) (_ : LieGroup 𝓘(ℝ,E) ∞ K)
      (V : FrameAtlas (evalGroup (unitaryGroup L η)) f)
      (D : LieFrames ℂ S.model G.model G.carrier U)
      (R : LieFrames ℝ S.model E K V) (C : LieFrames.Change D R),
      D.e = polarizedModel A ∧ R.e = unitaryModel A η ∧ C.hom = K.subtype ∧
      Function.Injective (tangentD ℝ E G.model (fun k => C.hom k) 1) ∧
      RegularFrames ℝ S.model X.model Z V ∧
      ∀ p : D.Total, (∃ r, C.inc r = p) ↔
        IsometricFrame (S := S) (X := X) m η (D.base p) (fun y => D.ev (p,y)) := by
  classical
  let η := m.form s₀ s₀
  let K := polarizedStabilizer A η
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := realManifold S
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ _
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have hr := forgetFrames (X := X) (S := S) h
  have h₀ := U.hcover s₀
  have hF := m.family s₀
  obtain ⟨hK,E,e,l,hi,_⟩ := metricStabilizerLie A (hF.kahler _ h₀) (hF.polarized _ h₀)
    (hF.scalar_eq _ h₀)
  obtain ⟨T⟩ := m.corrections η href
  let V := T.atlas hr
  have hv := T.regular hr
  obtain ⟨g,hg,dg⟩ := polarizedTransitions A h
  obtain ⟨k,hk,dk⟩ := unitaryTransitions A hv hK hi
  let D : LieFrames ℂ S.model G.model G.carrier U := ⟨polarizedModel A,g,hg.1,dg⟩
  let R : LieFrames ℝ S.model E K V := ⟨unitaryModel A η,k,hk.1,dk⟩
  let a := fun i s => if hs : s ∈ T.V i then (⟨T.a i s,T.lift i s hs⟩ : polarizedGroup L) else 1
  have ae (i s) (hs : s ∈ V.U i) (y : Y) : U.j i s (evalGroup _ (a i s) y) = V.j i s y := by
    unfold a
    rw [dite_eq_left (show s ∈ T.V i from hs)]
    rfl
  let C : LieFrames.Change D R :=
    { hom := K.subtype
      smooth := hi
      action := fun _ _ => rfl
      sub := T.sub
      a := fun i => (polarizedModel A).symm ∘ a i
      reg := fun i s hs => mixedTransition A hr hv (i := i) (j := i) (a i)
        (fun t ht => ae i t ht.2) s ⟨T.sub i hs,hs⟩
      eqn := by
        intro i s hs y
        change U.j i s (evalGroup _ ((polarizedModel A) ((polarizedModel A).symm (a i s))) y) = _
        rw [MulEquiv.apply_symm_apply]
        exact ae i s hs y }
  refine ⟨hK,E,e,l,V,D,R,C,rfl,rfl,rfl,?_,hv,?_⟩
  · let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞
    have he (g : G.carrier) : pull (A.act g) η = η ↔ ∃ k : K, K.subtype k = g :=
      ⟨fun h => ⟨⟨g,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩
    have hb := (A.compactAction K.subtype hi K.subtype_injective he).immersion
    intro a b hab
    exact hb (congrArg A.rho hab)
  · intro p
    have he := T.frame_iff hr p.frame.val
    constructor
    · rintro ⟨r,rfl⟩
      have hp : (C.inc r).frame.val = r.frame.val :=
        Prod.ext (C.base_inc r) (ContinuousMap.ext (C.ev_inc r))
      apply (T.frame_iff hr (C.inc r).frame.val).mp
      rw [hp]
      exact r.frame.property
    · intro hp
      let r : R.Total := ⟨⟨p.frame.val,he.mpr hp⟩⟩
      exact ⟨r,D.frame_ext (C.base_inc r) (C.ev_inc r)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
