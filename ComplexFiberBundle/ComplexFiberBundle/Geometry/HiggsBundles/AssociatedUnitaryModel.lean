import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedFiberKahlerMetric

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

open ComplexFiberBundle.Geometry.ChernConnections.Assoc423
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition56

namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TY" => (ModelWithCorners.tangent IY)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "FJ" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,D)
local notation "JY" => 𝓘(ℂ,Y.model)
local notation "JS" => 𝓘(ℂ,S.model)
local notation "JH" => 𝓘(ℂ,H.model)

/-- Coordinates of the fibre using the reduced section chosen at its centre.
This equivalence is with the original fibre of the quotient projection. -/
def Cover.centeredEquiv (U : Cover Q i) (s : S.carrier) :
    Y.carrier ≃ {x : X.carrier // Q.f x = s} where
  toFun y := ⟨Q.q (i.inc ((U.F s).σ s),y),
    (Q.over _ _).trans ((i.over _).trans ((U.F s).section_eq _ (U.covers s)))⟩
  invFun x := ((U.F s).chart.map x.val).2
  left_inv y := by
    change ((U.F s).chart.map (Q.q (i.inc ((U.F s).σ s),y))).2 = y
    rw [← (U.F s).inv s (U.covers s),
      (U.F s).chart.map.right_inv (((U.F s).chart.target_iff (s,y)).mpr (U.covers s))]
  right_inv x := by
    apply Subtype.ext
    let a := U.F s
    have hx : x.val ∈ a.chart.map.source := by
      apply (a.chart.source_iff _).mpr
      rw [x.property]
      exact U.covers s
    have he : (s,(a.chart.map x.val).2) = a.chart.map x.val :=
      Prod.ext ((a.chart.over _ hx).trans x.property).symm rfl
    change Q.q (i.inc (a.σ s),(a.chart.map x.val).2) = x.val
    rw [← a.inv s (U.covers s),he,a.chart.map.left_inv hx]

theorem Cover.centeredEquiv_apply (U : Cover Q i) (s : S.carrier) (y : Y.carrier) :
    (U.centeredEquiv s y).val = Q.q (i.inc ((U.F s).σ s),y) := rfl

theorem Cover.map_centeredEquiv (U : Cover Q i) (j s : S.carrier)
    (hs : s ∈ U.patch j) (y : Y.carrier) :
    (U.F j).chart.map (U.centeredEquiv s y).val = (s,U.e j s y) := by
  apply Prod.ext
  · have hx : (U.centeredEquiv s y).val ∈ (U.F j).chart.map.source := by
      apply ((U.F j).chart.source_iff _).mpr
      rw [(U.centeredEquiv s y).property]
      exact hs
    exact ((U.F j).chart.over _ hx).trans (U.centeredEquiv s y).property
  · change ((U.F j).chart.map (U.centeredEquiv s y).val).2 =
      transition (U.F j).chart (U.F s).chart s y
    rw [transition_apply _ _ hs (U.covers s),rawChange,(U.F s).inv s (U.covers s)]
    rfl

theorem Cover.quotient_e (U : Cover Q i) (j s : S.carrier)
    (hs : s ∈ U.patch j) (y : Y.carrier) :
    Q.q (i.inc ((U.F j).σ s),U.e j s y) = (U.centeredEquiv s y).val := by
  have hx : (U.centeredEquiv s y).val ∈ (U.F j).chart.map.source := by
    apply ((U.F j).chart.source_iff _).mpr
    rw [(U.centeredEquiv s y).property]
    exact hs
  rw [← (U.F j).inv s hs,← U.map_centeredEquiv j s hs y,(U.F j).chart.map.left_inv hx]

theorem Cover.e_overlap (U : Cover Q i) (j l s : S.carrier)
    (hj : s ∈ U.patch j) (hl : s ∈ U.patch l) (y : Y.carrier) :
    transition (U.F l).chart (U.F j).chart s y = U.e l s ((U.e j s).symm y) := by
  obtain ⟨z,rfl⟩ := (U.e j s).surjective y
  rw [Equiv.symm_apply_apply,transition_apply _ _ hl hj,rawChange,(U.F j).inv _ hj,
    U.quotient_e j s hj z,U.map_centeredEquiv l s hl z]

theorem Cover.e_hol (U : Cover Q i) (j s : S.carrier) (hs : s ∈ U.patch j) :
    MDifferentiable JY JY (U.e j s) :=
  reduced_hol (U.F j) (U.F s) ⟨hs,U.covers s⟩

theorem Cover.e_holInv (U : Cover Q i) (j s : S.carrier) (hs : s ∈ U.patch j) :
    MDifferentiable JY JY (U.e j s).symm := by
  rw [Cover.e, transition_symm _ _ hs (U.covers s)]
  exact reduced_hol (U.F s) (U.F j) ⟨U.covers s,hs⟩

private theorem smooth_fibre_change (a b : ReducedFrame Q i) (s : S.carrier)
    (ha : s ∈ a.chart.base) (hb : s ∈ b.chart.base) :
    ContMDiff IY IY ∞ (fun y => transition a.chart b.chart s y) := by
  intro y
  have hp : ContMDiffAt IY IP ∞ (fun v : Y.carrier => (s,v)) y :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact (transition_smooth a.chart b.chart ha hb y).comp y hp

theorem Cover.e_fiberSmooth (U : Cover Q i) (j s : S.carrier) (hs : s ∈ U.patch j) :
    RealDiffeomorphism Y Y (U.e j s) := by
  constructor
  · exact smooth_fibre_change (U.F j) (U.F s) s hs (U.covers s)
  · rw [Cover.e, transition_symm _ _ hs (U.covers s)]
    exact smooth_fibre_change (U.F s) (U.F j) s (U.covers s) hs

/-- The changes of coordinates use only the two fixed local sections.
Their joint smoothness does not require smooth choices of centred frames. -/
theorem Cover.smooth_overlap (U : Cover Q i) (j l : S.carrier) :
    SmoothChange S Y (U.patch j ∩ U.patch l)
      (fun p => transition (U.F l).chart (U.F j).chart p.1 p.2) := by
  rintro ⟨s,y⟩ hs
  exact (transition_smooth (U.F l).chart (U.F j).chart hs.2 hs.1 y).contMDiffWithinAt

/-- The associated bundle with the model fibre represented in its centred
frame. Every chart is biholomorphic on each fibre. -/
def Cover.model (U : Cover Q i) : UnitaryModel S Y where
  patch := U.patch
  patchOpen j := (U.F j).open_base
  covers := U.covers
  e := U.e
  fiberSmooth := U.e_fiberSmooth
  overlaps j l := ⟨_,U.smooth_overlap j l,U.e_overlap j l⟩
  smoothJ j := smoothProductJ S Y (U.patch j) (U.e j) (U.e_hol j) (U.e_holInv j)
  hol := U.e_hol
  holInv := U.e_holInv

/-- In the associated family, trivializing the point over s at j yields
the representative of the same quotient point in the j-th section. -/
theorem Cover.trivialize_quotient (U : Cover Q i) (hne : S.carrier → Nonempty Y.carrier)
    (j s : S.carrier) (hs : s ∈ U.patch j) (y : Y.carrier) :
    Q.q (i.inc ((U.F j).σ s),(U.model.family hne).trivialize j s hs y) =
      (U.centeredEquiv s y).val :=
  U.quotient_e j s hs y

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
