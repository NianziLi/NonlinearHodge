import NonlinearBKNMorphism.Examples.EllipticSections.TranslationFrame

/-!
# Product frames for elliptic and affine fibers

Both constructions use the real quotient spaces and holomorphic maps
of the suspensions, with the same period parameters as the monodromy.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections

open Subexamples.Conic.Elliptic TranslationFrame Filter Set Topology
open scoped Manifold Topology ContDiff
local notation "E" => ℂ × ℂ
local notation "J" => 𝓘(ℂ,ℂ)
local notation "K" => 𝓘(ℂ,ℂ × ℂ)
local notation "R" => 𝓘(ℝ,ℂ)
local notation "T" => 𝓘(ℝ,ℂ × ℂ)
local notation "P" => (ModelWithCorners.prod J J)

variable (L M : PeriodPair)

theorem atlas_projection (z : ℂ) :
    HasMFDerivAt J J (projection M) z (ContinuousLinearMap.id ℂ ℂ) := by
  let v := ((covering M).surjective (projection M z)).choose
  obtain ⟨c,hc⟩ := translation M v z (mem_chart_source ℂ (projection M z))
  exact ⟨(covering M).continuous.continuousAt,
    (((hasFDerivAt_id z).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩

def fiberAtlas (y : Base M) : OpenPartialHomeomorph ℂ (Base M) :=
  (chartAt ℂ (0 : Base M)).symm.trans (Homeomorph.addRight y).toOpenPartialHomeomorph

theorem fiberAtlas_map (y : Base M) :
    ⇑(fiberAtlas M y) = (fun z => projection M z + y) := by
  change (fun z => (atlasChart M _).symm z + y) = _
  rw [atlasChart_symm]

def ellipticFrame (a : Base M) : Frame (Base L) (Space L M a) (Base M) where
  f := project L M a
  df := project_derivative L M a
  e r := productChart L M a ((covering L).surjective r).choose
  src _ := rfl
  tgt _ := rfl
  base _ _ := rfl
  direct _ _ hx := (productChart_derivative L M a _ _ hx).mdifferentiableAt
  inverse _ := block_derivative L M a
  fiber := fiberAtlas M
  domain := (chartAt ℂ (0 : Base M)).target
  common y := Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
  cover y := by
    refine ⟨mem_univ _,?_⟩
    change y + -y ∈ (chartAt ℂ (0 : Base M)).source
    rw [add_neg_cancel]
    exact mem_chart_source _ _
  fiberD y z := by
    rw [fiberAtlas_map]
    exact (translate_derivative M y (projection M z)).comp z (atlas_projection M z)
  fiberInv y z hz := by
    have h : z + -y ∈ (chartAt ℂ (0 : Base M)).source := hz.2
    exact ((mdifferentiable_chart (I := J) (0 : Base M)).mdifferentiableAt h).comp z
      (translate_derivative M (-y) z).mdifferentiableAt

namespace Affine

def affineFrame (b : ℂ) : Frame (Base L) (Space L b) ℂ where
  f := project L b
  df := project_derivative L b
  e r := spaceChart L b ((covering L).surjective r).choose
  src _ := rfl
  tgt _ := rfl
  base _ _ := rfl
  direct r x hx := by
    let k := spaceChart L b ((covering L).surjective r).choose
    have hk : MDifferentiableAt K K k x :=
      ((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := K) (n := ∞)
          (show k ∈ atlas E (Space L b) from mem_range_self _))).contMDiffAt
            (k.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have h₁ : MDifferentiableAt K J Prod.fst (k x) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have h₂ : MDifferentiableAt K J Prod.snd (k x) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    exact (h₁.comp x hk).prodMk (h₂.comp x hk)
  inverse r z := by
    have h : HasMFDerivAt P K (id : E → E) z (ContinuousLinearMap.id ℂ E) :=
      ⟨continuousAt_id,(hasFDerivAt_id z).hasFDerivWithinAt⟩
    exact (quotient_derivative L b z).comp z h
  fiber _ := OpenPartialHomeomorph.refl ℂ
  domain := univ
  common _ := rfl
  cover _ := mem_univ _
  fiberD _ _ := (hasFDerivAt_id _).hasMFDerivAt
  fiberInv _ _ _ := mdifferentiableAt_id

end Affine

end NonlinearBKNMorphism.Examples.EllipticSections
