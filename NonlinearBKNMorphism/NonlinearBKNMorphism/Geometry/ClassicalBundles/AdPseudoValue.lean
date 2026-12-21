import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdRepresentative

/-!
# Principal pseudo-curvature in the orbit quotient

The mixed term of the preceding calculation is in order (0,1), (1,0).
The associated-bundle expression uses the reversed order. Alternating it
with that sign gives exactly the real two-form of the first paper.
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

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)
  (T : InvariantHiggs D)

def pseudo02Coeff (v : S.model) := component (potential D Ω (frameGauge D s i)) false v

def pseudoHiggsCoeff (v : S.model) := adModel D s i (higgsComponent D s T v)

def mixedValue (v w : S.model) : adFiber D s :=
  nablaAd D Ω s i false v (higgsComponent D s T w) -
    thetaAd D s i T w (connectionComponent D Ω s i false v s)

theorem eval_mixedValue (v w : S.model) :
    adEval D (based D s i) (mixedValue D Ω s i T v w) =
      -principal11 S G (pseudo02Coeff D Ω s i) (pseudoHiggsCoeff D s i T) w v := by
  unfold mixedValue
  rw [ad_pseudo_mixed,map_add,adDifferential,eval_adClass,eval_adBracket,
    connectionComponent_at,eval_adClass]
  unfold principal11 pseudo02Coeff pseudoHiggsCoeff
  rw [neg_neg,frameGauge_component,adModel_zero,higgsComponent_at]
  rfl

/-- Alternation on two real tangent vectors in the adjoint fiber. -/
def adPseudoValue (v w : S.model) : adFiber D s :=
  (nablaAd D Ω s i false v (connectionComponent D Ω s i false w) -
    nablaAd D Ω s i false w (connectionComponent D Ω s i false v)) +
  (mixedValue D Ω s i T v w - mixedValue D Ω s i T w v) +
  (thetaAd D s i T v (toAdForm D T s w) - thetaAd D s i T w (toAdForm D T s v))

theorem ad_pseudo_value (v w : S.model) :
    adPseudoValue D Ω s i T v w =
      quotientAd D s (Quot.mk (adjointRelation D s)
        (based D s i,principalValue S G (pseudo02Coeff D Ω s i)
          (pseudoHiggsCoeff D s i T) v w)) := by
  apply (adEval D (based D s i)).injective
  unfold adPseudoValue
  rw [ad_curvature,ad_pseudo_holomorphic,map_add,map_add,eval_adClass,
    map_sub,eval_mixedValue,eval_mixedValue,neg_sub_neg,eval_adBracket,
    quotientAd_class,eval_adClass,principalValue,half_exterior]
  have h (a : S.model) :
      pseudoHiggsCoeff D s i T a 0 = adEval D (based D s i) (toAdForm D T s a) := by
    rw [pseudoHiggsCoeff,adModel_zero,higgsComponent_at]
  rw [h,h]
  rfl

/-- For principal Dolbeault and Higgs data with these local coefficients,
the value is the descended pseudo-curvature of the associated-bundle theorem. -/
theorem ad_pseudo_descent (hG : HolomorphicProduct G) (F : PrincipalCover D)
    (A : PrincipalDolbeault D F) (H : AdjointHiggsField D F)
    (hA : ∀ v, pseudo02Coeff D Ω s (F s) v =ᶠ[𝓝 0] form01 S G A.B s s v)
    (hH : ∀ v, pseudoHiggsCoeff D s (F s) T v =ᶠ[𝓝 0] form10 S G H.T s s v)
    (v w : S.model) :
    adPseudoValue D Ω s (F s) T v w =
      quotientAd D s (NzLean.NonlinearHarmonicMetrics.Lemma54.principalPseudoCurvature
        D hG F A H s v w) := by
  have h : principalValue S G (pseudo02Coeff D Ω s (F s)) (pseudoHiggsCoeff D s (F s) T)
      v w = principalValue S G (form01 S G A.B s s) (form10 S G H.T s s) v w := by
    unfold principalValue principal02 principal11 delta
    rw [(hA v).fderiv_eq,(hA w).fderiv_eq,(hH v).fderiv_eq,(hH w).fderiv_eq,
      (hA v).self_of_nhds,(hA w).self_of_nhds,(hH v).self_of_nhds,(hH w).self_of_nhds]
  rw [ad_pseudo_value,h,← principal_representative D hG F A H s s (F s).mem]
  rfl

end NonlinearBKNMorphism.ClassicalBundles.Principal
