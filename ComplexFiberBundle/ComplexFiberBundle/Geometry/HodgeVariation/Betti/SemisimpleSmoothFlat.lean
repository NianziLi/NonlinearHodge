import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleLocalSystem
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkingSmooth
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkingFlat

/-! # Smoothness and flatness of the descended Gauss–Manin splitting -/

noncomputable section

open Filter VectorField
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2800000

universe u v w

attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.LocallyMarked) {x : D.total.carrier}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TB" => (ModelWithCorners.tangent IB)

def liftField (u : ∀ s : S.carrier, TangentSpace IB s) (y : D.total.carrier) :
    TangentSpace IX y :=
  (a.descend y).gm.val (u (D.projection y))

theorem liftField_projects (u : ∀ s : S.carrier, TangentSpace IB s) (x : D.total.carrier) :
    mfderiv IX IB D.projection x (a.liftField u x) = u (D.projection x) := by
  rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)).mfderiv]
  exact (a.descend x).gm.property _

include h

/-- Smoothness on the pullback tangent bundle, tested on arbitrary
parameter spaces and tangent vectors along a map. -/
theorem gm_smooth_along {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] {p : P} {f : P → D.total.carrier}
    {u : ∀ t, TangentSpace IB (D.projection (f t))}
    (hf : ContMDiffAt I IX ∞ f p)
    (hu : ContMDiffAt I TB ∞
      (fun t => (⟨D.projection (f t),u t⟩ : TangentBundle IB S.carrier)) p) :
    ContMDiffAt I TX ∞
      (fun t => (⟨f t,(a.descend (f t)).gm.val (u t)⟩ : TangentBundle IX D.total.carrier)) p := by
  obtain ⟨i,hi,M,hm⟩ := h (f p)
  apply M.lift_smooth_along (w := fun t => (a.descend (f t)).gm.val (u t)) hf hu
  filter_upwards [hf.continuousAt.eventually (a.gm_local_lift M hm)] with t ht
  obtain ⟨ht,he⟩ := ht
  exact ⟨ht,by rw [he]⟩

theorem liftField_smooth {u : ∀ s : S.carrier, TangentSpace IB s}
    (hu : ContMDiffAt IB TB ∞ (fun s => (⟨s,u s⟩ : TangentBundle IB S.carrier))
      (D.projection x)) :
    ContMDiffAt IX TX ∞ (fun y => (⟨y,a.liftField u y⟩ : TangentBundle IX D.total.carrier)) x := by
  obtain ⟨i,hi,M,hm⟩ := h x
  apply M.lift_smooth (w := a.liftField u) hu
  filter_upwards [a.gm_local_lift M hm] with y hy
  obtain ⟨hy,he⟩ := hy
  exact ⟨hy,by rw [liftField,he]⟩

/-- Involutivity for arbitrary locally horizontal fields. Neither field
has to project to a vector field on the base. -/
theorem horizontal_bracket {b c : (y : D.total.carrier) → TangentSpace IX y}
    (hb : MDifferentiableAt IX TX (fun y => (b y : TangentBundle IX D.total.carrier)) x)
    (hc : MDifferentiableAt IX TX (fun y => (c y : TangentBundle IX D.total.carrier)) x)
    (zb : ∀ᶠ y in 𝓝 x, ∃ μ : S.model, (a.descend y).gm.val μ = b y)
    (zc : ∀ᶠ y in 𝓝 x, ∃ μ : S.model, (a.descend y).gm.val μ = c y) :
    ∃ μ : S.model, (a.descend x).gm.val μ = mlieBracket IX b c x := by
  obtain ⟨i,hi,M,hm⟩ := h x
  rw [a.gm_of_markedAt M hm.self_of_nhds]
  apply M.horizontal_bracket _ hb hc
  · filter_upwards [hm,zb] with y hy he
    rw [a.gm_of_markedAt M hy] at he
    exact fun _ => he
  · filter_upwards [hm,zc] with y hy he
    rw [a.gm_of_markedAt M hy] at he
    exact fun _ => he

theorem bracket_is_horizontal {u v : ∀ s : S.carrier, TangentSpace IB s}
    (hu : ContMDiffAt IB TB ∞ (fun s => (u s : TangentBundle IB S.carrier)) (D.projection x))
    (hv : ContMDiffAt IB TB ∞ (fun s => (v s : TangentBundle IB S.carrier)) (D.projection x)) :
    ∃ μ : S.model, (a.descend x).gm.val μ =
      mlieBracket IX (a.liftField u) (a.liftField v) x :=
  a.horizontal_bracket h ((a.liftField_smooth h hu).mdifferentiableAt (by simp))
    ((a.liftField_smooth h hv).mdifferentiableAt (by simp))
    (Eventually.of_forall fun y => ⟨u (D.projection y),rfl⟩)
    (Eventually.of_forall fun y => ⟨v (D.projection y),rfl⟩)

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
