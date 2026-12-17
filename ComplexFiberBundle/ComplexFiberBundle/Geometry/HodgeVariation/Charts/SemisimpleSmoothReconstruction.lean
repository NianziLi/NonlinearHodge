import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleClosedB
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleSmoothSymplectic

/-! # The twisted Simpson mechanism from a compatible semisimple atlas

The input is the smooth-locus chart comparison, not an assertion of the
existence of those charts for an arbitrary group or family of curves.
The statement uses the original real tangent sequence on the total space.
-/

noncomputable section

open Filter VectorField
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2600000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TB" => (ModelWithCorners.tangent IB)

theorem VariationAtlas.normalization {x : D.total.carrier} (b : NativeVertical D x) :
    let r := a.descend x
    let norm := fun v => Real.sqrt (r.metric v v)
    norm ((r.A - r.B) b) = Real.sqrt 2 * norm b := by
  obtain ⟨i,hi⟩ := a.covers x
  rw [a.descend_eq i hi]
  let m := a.chart i x hi
  have norm (w : NativeVertical D x) : Real.sqrt (m.metric w w) = ‖m.frame w‖ := by
    unfold LocalVariation.metric
    rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  change Real.sqrt (m.metric ((m.complexA - m.complexB) b) ((m.complexA - m.complexB) b)) =
    Real.sqrt 2 * Real.sqrt (m.metric b b)
  rw [norm,norm]
  exact localTwist_norm_difference m.a m.hx m.model b

/-- All smoothness assertions here are tested on arbitrary real
normed-space parametrizations. The individual smoothness lemmas also
allow parameter manifolds. -/
structure SmoothReconstruction : Prop where
  local_equations : a.Solves a.descend
  unique : ∀ r, a.Solves r → r = a.descend
  laws : ∀ x, (a.descend x).Laws
  normalization : ∀ x (b : NativeVertical D x),
    let r := a.descend x
    let norm := fun v => Real.sqrt (r.metric v v)
    norm ((r.A - r.B) b) = Real.sqrt 2 * norm b
  orthogonal : ∀ x (L : NativeLift D x), L = (a.descend x).symplectic ↔
    ∀ μ v, realProjection (E := D.total.model) (B := S.model) D.projection x v = 0 →
      a.energyForm x (L.val μ) v = 0
  flat : ∀ x (b c : ∀ s : S.carrier, TangentSpace IB s),
    ContMDiffAt IB TB ∞ (fun s => (b s : TangentBundle IB S.carrier)) (D.projection x) →
    ContMDiffAt IB TB ∞ (fun s => (c s : TangentBundle IB S.carrier)) (D.projection x) →
    mlieBracket IX (a.liftField b) (a.liftField c) x = a.liftField (mlieBracket IB b c) x
  lifts : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → D.total.carrier} {t : U} (μ : ∀ y, TangentSpace IB (D.projection (f y))),
    ContMDiffAt 𝓘(ℝ,U) IX ∞ f t →
    ContMDiffAt 𝓘(ℝ,U) TB ∞
      (fun y => (⟨D.projection (f y),μ y⟩ : TangentBundle IB S.carrier)) t →
    ContMDiffAt 𝓘(ℝ,U) TX ∞
      (fun y => (⟨f y,(a.descend (f y)).gm.val (μ y)⟩ : TangentBundle IX D.total.carrier)) t ∧
    ContMDiffAt 𝓘(ℝ,U) TX ∞
      (fun y => (⟨f y,(a.descend (f y)).symplectic.val (μ y)⟩ : TangentBundle IX D.total.carrier)) t
  twist : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → D.total.carrier} {t : U} (b : ∀ y, NativeVertical D (f y)),
    SmoothVerticalAt 𝓘(ℝ,U) f b t →
    SmoothVerticalAt 𝓘(ℝ,U) f (fun y => (a.laws (f y)).twist (b y)) t ∧
    SmoothVerticalAt 𝓘(ℝ,U) f (fun y => (a.laws (f y)).twist.symm (b y)) t
  metric : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → D.total.carrier} {t : U} (b c : ∀ y, NativeVertical D (f y)),
    SmoothVerticalAt 𝓘(ℝ,U) f b t → SmoothVerticalAt 𝓘(ℝ,U) f c t →
    ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,ℝ) ∞ (fun y => (a.descend (f y)).metric (b y) (c y)) t
  energy_closed : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → D.total.carrier} {t : U}, ContMDiffAt 𝓘(ℝ,U) IX ∞ f t → ClosedAlong D a.energyForm f t
  fiber_closed : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → D.total.carrier} {t : U}, ContMDiffAt 𝓘(ℝ,U) IX ∞ f t →
    (∀ᶠ y in 𝓝 t, D.projection (f y) = D.projection (f t)) →
    ClosedAlong D a.formB f t ∧ ClosedAlong D a.formAB f t

/-- Semisimple reconstruction from local models on a smooth locus.
All geometric chart and potential assumptions are in the two arguments. -/
theorem theorem_6_32_semisimple_of_atlas (h : a.SmoothPatches) : SmoothReconstruction a where
  local_equations := a.solves
  unique _ := a.unique
  laws := a.laws
  normalization _ := a.normalization
  orthogonal _ := a.symplectic_orthogonal_iff
  flat _ _ _ hu hv := a.gm_bracket (a.locallyMarked h) hu hv
  lifts _ hf hu :=
    ⟨a.gm_smooth_along (a.locallyMarked h) hf hu,
      a.symplectic_smooth_along (a.locallyMarked h) hf hu⟩
  twist _ hb := ⟨a.twist_smooth h hb,a.twist_inverse_smooth h hb⟩
  metric _ _ hb hc := a.metric_smooth h hb hc
  energy_closed hf := a.energyPullback_closed h hf
  fiber_closed hf hover := (a.fiber_forms_closed h hf hover).2

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
