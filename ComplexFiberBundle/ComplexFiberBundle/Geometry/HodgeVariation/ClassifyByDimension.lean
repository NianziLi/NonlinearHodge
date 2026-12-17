import ComplexFiberBundle.Geometry.HodgeVariation.GlueDimensionStrata
import ComplexFiberBundle.Geometry.HodgeVariation.GlueMarkedComparisons

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f)

open SurfaceMarking.MarkedGluing
namespace Strata

variable {Z T : Type*} [TopologicalSpace Z]

/-- Pullback commutes with restriction to a dimension stratum. -/
def pullbackStratum (q : Z → T) (φ : S → T) (d : ℕ) :
    Pullback q (fun s : ↥(stratum A d) => φ s.val) ≃ₜ
      {w : Pullback q φ // A.baseDimension w.val.1 = d} where
  toFun w := ⟨⟨(w.val.1.val,w.val.2),w.property⟩,w.val.1.property⟩
  invFun w := ⟨(⟨w.val.val.1,w.property⟩,w.val.val.2),w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd
  continuous_invFun := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply Continuous.prodMk
    · apply IsEmbedding.subtypeVal.continuous_iff.mpr
      exact (continuous_subtype_val.comp continuous_subtype_val).fst
    · exact (continuous_subtype_val.comp continuous_subtype_val).snd

variable (q : Z → T)
  (H : ∀ d, (↥(stratum A d) → T) → Prop)
  (I : ∀ d (ψ : ↥(stratum A d) → T), (↥(f ⁻¹' stratum A d) ≃ₜ Pullback q ψ) → Prop)

/-- A single global pullback isomorphism whose restrictions have property I. -/
def OnStrata (φ : S → T) (e : Y ≃ₜ Pullback q φ) : Prop :=
  ∀ d, ∃ l, I d (fun s => φ s.val) l ∧
    ∀ y : ↥(f ⁻¹' stratum A d), e y.val = (pullbackStratum A q φ d (l y)).val

theorem unique_iso (φ : S → T)
    (h : ∀ d, ∃! l, I d (fun s => φ s.val) l) :
    ∃! e, OnStrata A q I φ e := by
  choose l hl using fun d => (h d).exists
  have hu : ∀ d k, I d (fun s => φ s.val) k → k = l d :=
    fun d _ hk => (h d).unique hk (hl d)
  have hD : IsLocallyConstant (fun y => A.baseDimension (f y)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    exact A.continuous.continuousAt.tendsto.eventually
      ((IsLocallyConstant.iff_eventually_eq _).mp (baseDimension_locallyConstant A) (f y))
  have hE : IsLocallyConstant (fun w : Pullback q φ => A.baseDimension w.val.1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun w => ?_
    exact continuous_subtype_val.fst.continuousAt.tendsto.eventually
      ((IsLocallyConstant.iff_eventually_eq _).mp (baseDimension_locallyConstant A) w.val.1)
  obtain ⟨e,he⟩ := glue_homeomorph hD hE (fun d => (l d).trans (pullbackStratum A q φ d))
  refine ⟨e,fun d => ⟨l d,hl d,he d⟩,?_⟩
  intro e' he'
  apply Homeomorph.ext
  intro y
  let d := A.baseDimension (f y)
  let x : ↥(f ⁻¹' stratum A d) := ⟨y,rfl⟩
  obtain ⟨k,hk,eq⟩ := he' d
  rw [hu d k hk] at eq
  exact (eq x).trans (he d x).symm

/-- Local uniqueness glues to global uniqueness of both the classifying
map and the marked isomorphism, with a single fixed target. -/
theorem unique_classification
    (uniq : ∀ d ψ e g, I d ψ e → I d ψ g → e = g)
    (h : ∀ d, ∃! ψ, H d ψ ∧ ∃! l, I d ψ l) :
    ∃! φ : S → T, (∀ d, H d (fun s => φ s.val)) ∧ ∃! e, OnStrata A q I φ e := by
  choose ψ hp using fun d => (h d).exists
  let φ := assemble A.baseDimension ψ
  have eq (d : ℕ) : (fun s : ↥(stratum A d) => φ s.val) = ψ d :=
    funext (assemble_eq A.baseDimension ψ d)
  have hi : ∀ d, ∃! l, I d (fun s => φ s.val) l := by
    intro d
    exact Eq.mpr (congrArg (fun θ => ∃! l, I d θ l) (eq d)) (hp d).2
  refine ⟨φ,⟨fun d => ?_,unique_iso A q I φ hi⟩,?_⟩
  · rw [eq]
    exact (hp d).1
  · rintro φ' ⟨hh,he⟩
    funext s
    let d := A.baseDimension s
    obtain ⟨e,he'⟩ := he.exists
    obtain ⟨l,hl,_⟩ := he' d
    have hi' : ∃! l, I d (fun s => φ' s.val) l := by
      refine ⟨l,hl,?_⟩
      intro l' hl'
      exact uniq d _ l' l hl' hl
    have eq' := (h d).unique ⟨hh d,hi'⟩ (hp d)
    exact congrFun eq' ⟨s,rfl⟩

end Strata

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
