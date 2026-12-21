import NonlinearBKNMorphism.Geometry.Subfibrations.Cartesian
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

open scoped Manifold ContDiff Topology
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter

/-!
# Differential of a Cartesian inclusion

The preferred charts are restrictions of smooth functions on the ambient
product. Consequently a map into the pullback is smooth precisely when
both projections are smooth, and their derivatives jointly detect tangent
vectors. The rank formula identifies the tangent image at every point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

variable {B D E F S M X : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace M] [ChartedSpace D M]
  [TopologicalSpace X] [ChartedSpace F X]
  {p : M → S} {f : X → S} [ChartedSpace E (Cartesian p f)]

local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)

/-- The coordinate functions on the pullback extend locally to the
ambient product. This is checked directly for each atlas below. -/
structure Smooth (D F E : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace D M] [ChartedSpace F X] (p : M → S) (f : X → S)
    [ChartedSpace E (Cartesian p f)] : Prop where
  left : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ («over» p f)
  right : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (forget p f)
  read : ∀ t : Cartesian p f, ∃ r : M × X → E,
    ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,F)) 𝓘(ℝ,E) ∞ r t.val ∧
      (chartAt E t : Cartesian p f → E) = r ∘ Subtype.val

namespace Smooth

omit [TopologicalSpace S] in
theorem of_charts
    (hr : ∀ t : Cartesian p f, ∃ r : M × X → E,
      ContMDiffAt ((IM).prod IX) IE ∞ r t.val ∧
        (chartAt E t : Cartesian p f → E) = r ∘ Subtype.val)
    (hw : ∀ t : Cartesian p f, ContMDiffAt IE ((IM).prod IX) ∞
      (Subtype.val ∘ (chartAt E t).symm) (chartAt E t t)) :
    Smooth D F E p f := by
  have hi : ContMDiff IE ((IM).prod IX) ∞ (Subtype.val : Cartesian p f → M × X) := by
    intro t
    rw [contMDiffAt_iff_source]
    exact (hw t).contMDiffWithinAt
  exact ⟨hi.fst,hi.snd,hr⟩

variable (h : Smooth D F E p f)

omit [TopologicalSpace S] in
include h in
theorem inclusion :
    ContMDiff IE ((IM).prod IX) ∞ (Subtype.val : Cartesian p f → M × X) :=
  h.left.prodMk h.right

omit [TopologicalSpace S] in
include h in
theorem map_iff {G N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace N] [ChartedSpace G N] (l : N → Cartesian p f) :
    ContMDiff 𝓘(ℝ,G) IE ∞ l ↔
      ContMDiff 𝓘(ℝ,G) IM ∞ («over» p f ∘ l) ∧ ContMDiff 𝓘(ℝ,G) IX ∞ (forget p f ∘ l) := by
  refine ⟨fun a => ⟨h.left.comp a, h.right.comp a⟩,?_⟩
  rintro ⟨a,b⟩ y
  obtain ⟨r,hr,he⟩ := h.read (l y)
  rw [contMDiffAt_iff_target]
  have hl : Continuous l := continuous_induced_rng.mpr (a.continuous.prodMk b.continuous)
  refine ⟨hl.continuousAt,?_⟩
  change ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ (chartAt E (l y) ∘ l) y
  rw [he]
  exact hr.comp (f := fun y => (l y).val) y ((a y).prodMk (b y))

omit [TopologicalSpace S] in
include h in
theorem injection [IsManifold IE ∞ (Cartesian p f)] (t : Cartesian p f) :
    Function.Injective (fun v : E =>
      (realD E D («over» p f) t v,realD E F (forget p f) t v)) := by
  obtain ⟨r,hr,he⟩ := h.read t
  have dc : realD E E (chartAt E t) t = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := IE)
  have di := (h.inclusion t).mdifferentiableAt (by simp)
  have da := (h.left t).mdifferentiableAt (by simp)
  have db := (h.right t).mdifferentiableAt (by simp)
  have dp := mfderiv_prodMk da db
  have d := mfderiv_comp t (hr.mdifferentiableAt (by simp)) di
  change mfderiv IE IE (r ∘ Subtype.val) t =
    (mfderiv ((IM).prod IX) IE r t.val).comp
      (mfderiv IE ((IM).prod IX) (fun z => («over» p f z,forget p f z)) t) at d
  rw [← he,dp] at d
  intro v w hvw
  have e (u : E) : mfderiv ((IM).prod IX) IE r t.val
      (realD E D («over» p f) t u, realD E F (forget p f) t u) = u := by
    exact (DFunLike.congr_fun d.symm u).trans (DFunLike.congr_fun dc u)
  exact (e v).symm.trans ((congrArg (mfderiv ((IM).prod IX) IE r t.val) hvw).trans (e w))

variable (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,B) ∞ f)
    (t : Cartesian p f)

include h hp hf in
theorem compatible (v : E) :
    realD D B p t.val.1 (realD E D («over» p f) t v) =
      realD F B f t.val.2 (realD E F (forget p f) t v) := by
  have he : p ∘ «over» p f = f ∘ forget p f := funext (fun z => z.property)
  have e := congrArg (fun m => realD E B m t) he
  rw [realD_comp t ((hp _).mdifferentiableAt (by simp))
      ((h.left t).mdifferentiableAt (by simp)),
    realD_comp t ((hf _).mdifferentiableAt (by simp))
      ((h.right t).mdifferentiableAt (by simp))] at e
  exact DFunLike.congr_fun e v

variable [IsManifold 𝓘(ℝ,E) ∞ (Cartesian p f)]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (hs : Function.Surjective (realD F B f t.val.2))
    (hr : Module.finrank ℝ E + Module.finrank ℝ B =
      Module.finrank ℝ D + Module.finrank ℝ F)

/-- The differential has exactly the linearized compatibility equation
as its range. No regularity of the rank of the base change is needed. -/
def tangent (h : Smooth D F E p f)
    (hp : ContMDiff IM IS ∞ p) (hf : ContMDiff IX IS ∞ f)
    (t : Cartesian p f) (hs : Function.Surjective (realD F B f t.val.2))
    (hr : Module.finrank ℝ E + Module.finrank ℝ B =
      Module.finrank ℝ D + Module.finrank ℝ F) :
    E ≃ₗ[ℝ] tangentPullback (realD D B p t.val.1).toLinearMap
      (realD F B f t.val.2).toLinearMap := by
  let A := (realD D B p t.val.1).toLinearMap
  let C := (realD F B f t.val.2).toLinearMap
  let L : E →ₗ[ℝ] tangentPullback A C :=
    ((realD E D («over» p f) t).toLinearMap.prod
      (realD E F (forget p f) t).toLinearMap).codRestrict _
        (fun v => (tangentPullback_iff A C _).2 (h.compatible hp hf t v))
  have hi : Function.Injective L := fun _ _ e => h.injection t (congrArg Subtype.val e)
  have hh : Function.Surjective C := hs
  have hd : Module.finrank ℝ E = Module.finrank ℝ (tangentPullback A C) := by
    rw [tangentPullback_rank A C hh]
    have hc := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hh,finrank_top] at hc
    linarith only [hc,hr]
  exact LinearEquiv.ofBijective L
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

theorem tangent_val (v : E) :
    (h.tangent hp hf t hs hr v).val =
      (realD E D («over» p f) t v,realD E F (forget p f) t v) := rfl

end Smooth
end NonlinearBKNMorphism.Subfibrations.Cartesian
