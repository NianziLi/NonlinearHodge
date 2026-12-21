import NonlinearBKNMorphism.Analysis.ChernLu.GeneralCover
import NonlinearBKNMorphism.Geometry.FlatBundles.UniversalCoverFromPaths
import NonlinearBKNMorphism.Geometry.Coverings.HolomorphicCoverAtlas
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.Lindelof

/-!
# Holomorphic universal path cover without compactness

Use the path classes and topology of the first paper, and its pullback
atlas for a local homeomorphism. The original based loop group acts by
inverse precomposition.
-/

noncomputable section
open Filter Set Topology unitInterval
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open ComplexFiberBundle.Geometry.FlatBundles.PathCover
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.ChernLu.Normal.General
universe u



private theorem coverLindelof {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] [SecondCountableTopology X] {p : E → X}
    (cov : IsCoveringMap p) (o : E) : LindelofSpace E := by
  let A := {γ : C(I, X) // γ 0 = p o}
  let H : C(I × A, X) := ⟨fun t => t.2.val t.1,
    (continuous_subtype_val.comp continuous_snd).eval continuous_fst⟩
  let f := ContinuousMap.const A o
  have h₀ (a : A) : H (0, a) = p (f a) := a.property
  let L := cov.liftHomotopy H f h₀
  let F : A → E := fun a => L (1, a)
  have hc : Continuous F := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Function.Surjective F := by
    intro q
    let δ := PathConnectedSpace.somePath o q
    let a : A := ⟨⟨p ∘ δ, cov.continuous.comp δ.continuous⟩, congrArg p δ.source⟩
    have e : p ∘ (fun t => L (t, a)) = p ∘ δ :=
      funext fun t => congrFun (cov.liftHomotopy_lifts H f h₀) (t, a)
    have e₀ : L (0, a) = δ 0 := (cov.liftHomotopy_zero H f h₀ a).trans δ.source.symm
    have h := cov.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const)) δ.continuous e 0 e₀
    exact ⟨a, (congrFun h 1).trans δ.target⟩
  have h := isLindelof_range hc
  rw [hs.range_eq] at h
  exact isLindelof_univ_iff.mp h



/-- The universal covering space based at the specified point. -/
def PathCover (K : PointedBase.{u}) := Total K.s₀.as

namespace PathCover

variable {K : PointedBase.{u}}

instance topology : TopologicalSpace (PathCover K) :=
  inferInstanceAs (TopologicalSpace (Total K.s₀.as))

def endpoint (p : PathCover K) : K.S.carrier := (show Total K.s₀.as from p).point

def label (K : PointedBase.{u}) : PathCover K ≃ K.Cover where
  toFun p := ⟨⟨endpoint p⟩, (show Total K.s₀.as from p).label⟩
  invFun q := (⟨q.1.as,q.2⟩ : Total K.s₀.as)
  left_inv _ := rfl
  right_inv _ := rfl

def origin (K : PointedBase.{u}) : PathCover K :=
  (⟨K.s₀.as,.refl _⟩ : Total K.s₀.as)

theorem covering (K : PointedBase.{u}) : IsCoveringMap (endpoint (K := K)) := by
  let _ := K.connected
  let _ : LocallyPathConnectedSpace K.S.carrier :=
    ChartedSpace.locallyPathConnectedSpace K.S.model _
  let _ : PathConnectedSpace K.S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  apply ComplexFiberBundle.Geometry.FlatBundles.PathCover.covering K.s₀.as
  intro x
  obtain ⟨U,hx,ho,_,h⟩ := exists_contractible_chart_neighborhood (V := K.S.model) x
    isOpen_univ (mem_univ x)
  exact ⟨U,hx,ho,inferInstance⟩

instance simplyConnected : SimplyConnectedSpace (PathCover K) :=
  ComplexFiberBundle.Geometry.FlatBundles.PathCover.simplyConnected (covering K)

instance t2 : T2Space (PathCover K) := covering_t2Space (S := K.S) (covering K)

instance charts : ChartedSpace K.S.model (PathCover K) :=
  liftedChartedSpace (S := K.S) (covering K).isLocalHomeomorph

instance analytic : IsManifold 𝓘(ℂ,K.S.model) ω (PathCover K) :=
  liftedIsManifold (S := K.S) (covering K).isLocalHomeomorph

instance smooth : IsManifold 𝓘(ℝ,K.S.model) ∞ (PathCover K) :=
  Subfibrations.realAtlasOfComplex _ _

instance countable : SecondCountableTopology (PathCover K) := by
  let : LindelofSpace (PathCover K) := coverLindelof (covering K) (origin K)
  obtain ⟨s,hs,h⟩ := countable_cover_nhds
    (fun p : PathCover K => chart_source_mem_nhds K.S.model p)
  exact ChartedSpace.secondCountable_of_countable_cover K.S.model h hs

/-- The categorical convention for based monodromy reverses the loop in
the left deck action. -/
instance action : MulAction K.PiOne (PathCover K) where
  smul γ p := (label K).symm (K.deck γ (label K p))
  one_smul p := by
    change (label K).symm (K.deck 1 (label K p)) = p
    rw [CoverAtlas.deck_one,Equiv.symm_apply_apply]
  mul_smul γ η p := by
    change (label K).symm (K.deck (γ * η) (label K p)) =
      (label K).symm (K.deck γ (label K ((label K).symm (K.deck η (label K p)))))
    rw [CoverAtlas.deck_mul,Equiv.apply_symm_apply]

theorem continuous_deck (γ : K.PiOne) : Continuous (fun p : PathCover K => γ • p) := by
  apply continuous_def.mpr
  intro U hu
  apply openCriterion.mpr
  intro p hp
  obtain ⟨V,hV,hp',hv⟩ := openCriterion.mp hu (γ • (show PathCover K from p)) hp
  refine ⟨V,hV,hp',?_⟩
  rintro q ⟨δ,hδ,he⟩
  refine hv _ ⟨δ,hδ,?_⟩
  change (Path.Homotopic.Quotient.trans γ.asIso.inv p.label).trans
    (Path.Homotopic.Quotient.mk δ) =
      Path.Homotopic.Quotient.trans γ.asIso.inv q.label
  rw [Path.Homotopic.Quotient.trans_assoc,he]

instance continuousAction : ContinuousConstSMul K.PiOne (PathCover K) := ⟨continuous_deck⟩

theorem localProjection (K : PointedBase.{u}) :
    IsLocalDiffeomorph 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model) ω (endpoint (K := K)) :=
  liftedLocalDiffeomorph (S := K.S) (covering K).isLocalHomeomorph

private def sheet (p : PathCover K) := (localProjection K p).choose

private theorem sheet_mem (p : PathCover K) : p ∈ (sheet p).source :=
  (localProjection K p).choose_spec.1

private theorem sheet_eq (p : PathCover K) : EqOn endpoint (sheet p) (sheet p).source :=
  (localProjection K p).choose_spec.2

def branch (p : PathCover K) : K.S.carrier → PathCover K := (sheet p).symm

private theorem branch_mem (p : PathCover K) : endpoint p ∈ (sheet p).target := by
  rw [sheet_eq p (sheet_mem p)]
  exact (sheet p).map_source (sheet_mem p)

theorem hol_endpoint : ContMDiff 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model) ω (endpoint (K := K)) := by
  intro p
  have hm := (sheet p).open_source.mem_nhds (sheet_mem p)
  exact ((sheet p).contMDiffOn_toFun.contMDiffAt hm).congr_of_eventuallyEq
    ((sheet_eq p).eventuallyEq_of_mem hm)

theorem hol_branch (p : PathCover K) :
    ContMDiffAt 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model) ω (branch p) (endpoint p) :=
  (sheet p).contMDiffOn_invFun.contMDiffAt ((sheet p).open_target.mem_nhds (branch_mem p))

def atlas (K : PointedBase.{u}) :
    CoverAtlas K K.S.model (PathCover K) K.S.carrier where
  label := label K
  base := Equiv.refl _
  branch := branch
  center p := by
    change (sheet p).symm (endpoint p) = p
    rw [sheet_eq p (sheet_mem p)]
    exact (sheet p).left_inv (sheet_mem p)
  right p := by
    change ∀ᶠ s in 𝓝 (endpoint p), endpoint ((sheet p).symm s) = s
    filter_upwards [(sheet p).open_target.mem_nhds (branch_mem p)] with s hs
    exact (sheet_eq p ((sheet p).map_target hs)).trans ((sheet p).right_inv hs)
  left p := by
    change ∀ᶠ q in 𝓝 p, (sheet p).symm (endpoint q) = q
    filter_upwards [(sheet p).open_source.mem_nhds (sheet_mem p)] with q hq
    rw [sheet_eq p hq]
    exact (sheet p).left_inv hq
  smooth := Subfibrations.smooth_of_complex (hol_endpoint.of_le (by simp))
  local_smooth p := Subfibrations.smoothAt_of_complex ((hol_branch p).of_le (by simp))

instance continuousDeck : (atlas K).ContinuousDeck := ⟨continuous_deck⟩

theorem surjective (K : PointedBase.{u}) : Function.Surjective (atlas K).π := by
  let _ := K.connected
  let _ : LocallyPathConnectedSpace K.S.carrier :=
    ChartedSpace.locallyPathConnectedSpace K.S.model _
  let _ : PathConnectedSpace K.S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  intro x
  exact ⟨(⟨x,.mk (PathConnectedSpace.somePath K.s₀.as x)⟩ : Total K.s₀.as),rfl⟩

end PathCover

namespace Canonical

abbrev cover (K : PointedBase.{u}) : ComplexManifold.{u} where
  carrier := PathCover K
  model := K.S.model
  smoothAtlas := PathCover.analytic

theorem hol_projection (K : PointedBase.{u}) :
    MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model) (PathCover.atlas K).π :=
  PathCover.hol_endpoint.mdifferentiable (by simp)

theorem hol_branch {K : PointedBase.{u}} (p : PathCover K) :
    MDifferentiableAt 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model) (PathCover.branch p) (PathCover.endpoint p) :=
  (PathCover.hol_branch p).mdifferentiableAt (by simp)

end Canonical

end NonlinearBKNMorphism.ChernLu.Normal.General
