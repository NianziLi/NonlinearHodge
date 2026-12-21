import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdCurvature

/-!
# Principal comparisons in a common adjoint bundle, Lemmas 2.35–2.37

All three comparisons and their curvature consequences use one smooth
principal frame. The statement also records the identifications of the
local coefficients with the actual horizontal lift and Higgs field.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)
  (T : InvariantHiggs D)

/-- The local comparisons use the trivial vertical connection in the exponential frame. -/
structure Comparison : Prop where
  horizontal : ∀ v, ∀ᶠ z in 𝓝 (0 : G.model),
    let u := mfderiv L J (exponentialSection D s i) (s,z) (v,expHorizontal D Ω s i v z)
    mfderiv J B D.proj (exponentialSection D s i (s,z)) u = v ∧
      Ω.omega (exponentialSection D s i (s,z)) u = 0
  types : ∀ t v, (fun z => splitC t (expHorizontal D Ω s i v z)
      (expHorizontal D Ω s i (Complex.I • v) z)) =ᶠ[𝓝 0] expCoefficient D Ω s i t v
  higgs : ∀ v, ∀ᶠ z in 𝓝 (0 : G.model),
    mfderiv L J (exponentialSection D s i) (s,z)
      (0,expHiggs D s i (higgsInFrame D s i T v) z) =
      (T.field (exponentialSection D s i (s,z)) v).val
  first_order : ∀ v,
    iotaSection D s i (sectionType D Ω s i true v) = connectionComponent D Ω s i true v s ∧
    iotaSection D s i (sectionType D Ω s i false v) = connectionComponent D Ω s i false v s ∧
    iotaSection D s i (T.field (i.sec s) v) = toAdForm D T s v
  section_iff : IsHiggsSectionAt D Ω s i T ↔
    (∀ v, formCoefficient D Ω s i false v = 0) ∧ toAdForm D T s = 0
  pullback : ∀ p v U, nablaAd D Ω s i p v U = adDifferential D s i p v U +
    (2 : ℂ)⁻¹ • adBracket D (connectionComponent D Ω s i p v s) (U s)
  linearized : ∀ v w, thetaAd D s i T v w = (2 : ℂ)⁻¹ • adBracket D (toAdForm D T s v) w
  curvature : ∀ p q v w,
    nablaAd D Ω s i p v (connectionComponent D Ω s i q w) -
    nablaAd D Ω s i q w (connectionComponent D Ω s i p v) =
    adClass D (based D s i) (NzLean.DifferentialGeometry.Lemma232.principalCurvature
      D Ω p q (frameGauge D s i) v w)
  pseudo_mixed : ∀ v w,
    nablaAd D Ω s i false v (higgsComponent D s T w) -
      thetaAd D s i T w (connectionComponent D Ω s i false v s) =
    adDifferential D s i false v (higgsComponent D s T w) +
      adBracket D (connectionComponent D Ω s i false v s) (toAdForm D T s w)
  pseudo_holomorphic : ∀ v w,
    thetaAd D s i T v (toAdForm D T s w) - thetaAd D s i T w (toAdForm D T s v) =
      adBracket D (toAdForm D T s v) (toAdForm D T s w)

theorem principal_comparison : Comparison D Ω s i T where
  horizontal := expHorizontal_lift D Ω s i
  types := expHorizontal_type D Ω s i
  higgs := expHiggs_field D s i T
  first_order v := by
    rw [connectionComponent_at,connectionComponent_at]
    exact principal_first_order D Ω s i T v
  section_iff := principal_higgsSection_iff D Ω s i T
  pullback p v U := by
    rw [connectionComponent_at]
    exact ad_pullback D Ω s i p v U
  linearized := ad_linearHiggs D s i T
  curvature := ad_curvature D Ω s i
  pseudo_mixed := ad_pseudo_mixed D Ω s i T
  pseudo_holomorphic := ad_pseudo_holomorphic D s i T

end NonlinearBKNMorphism.ClassicalBundles.Principal
