import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalSmoothVertical

/-!
# The comparison for the principal bundles of the associated-bundle construction

The same principal connection and Higgs action give the local adjoint
identities and the pseudo-curvature in the original orbit quotient.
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

open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics

theorem principal_comparison_of_cover (Ω : PrincipalConnection D) (F : PrincipalCover D)
    (A : PrincipalDolbeault D F) (H : AdjointHiggsField D F)
    (h : InducesDolbeault D Ω F A) (s : S.carrier) :
    Comparison D Ω s (F s) (coverHiggs D F H) ∧
    ∀ (hG : HolomorphicProduct G) (v w : S.model),
      adPseudoValue D Ω s (F s) (coverHiggs D F H) v w =
        quotientAd D s (NzLean.NonlinearHarmonicMetrics.Lemma54.principalPseudoCurvature
          D hG F A H s v w) :=
  ⟨principal_comparison D Ω s (F s) (coverHiggs D F H),
    fun hG => ad_pseudo_of_principal D Ω s F A H hG h⟩

theorem smooth_vertical_identification (Ω : PrincipalConnection D) :
    let _ := D.smoothTotal
    ContMDiff (ModelWithCorners.prod J K) (ModelWithCorners.prod J J) ∞ (fundamentalMap D) ∧
    ContMDiff (ModelWithCorners.prod J J) K ∞ (readOmega D Ω) ∧
    (∀ x, readOmega D Ω (fundamentalMap D x) = x.2) ∧
    (∀ p (v : verticalSpace D p), fundamentalEquiv D p (readOmega D Ω ⟨p,v.val⟩) = (v : verticalSpace D p)) := by
  refine ⟨fundamentalMap_smooth D,readOmega_smooth D Ω,readOmega_fundamental D Ω,?_⟩
  intro p v
  change fundamentalEquiv D p (Ω.omega p v.val) = v
  rw [omega_vertical,LinearEquiv.apply_symm_apply]

end NonlinearBKNMorphism.ClassicalBundles.Principal
