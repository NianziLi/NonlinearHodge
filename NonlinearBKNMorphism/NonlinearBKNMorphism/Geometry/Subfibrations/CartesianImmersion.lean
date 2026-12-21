import Mathlib.Geometry.Manifold.ImmersionDiff
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDifferential

/-! # The Cartesian inclusion as a closed smooth embedding with split differential -/

open scoped Manifold ContDiff Topology
open NonlinearBKNMorphism.Graphs.ComplexCoordinates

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


theorem closed_embedding [T2Space S] (hp : Continuous p) (hf : Continuous f) :
    Topology.IsClosedEmbedding (Subtype.val : Cartesian p f → M × X) :=
  (isClosed_eq (hp.comp continuous_fst) (hf.comp continuous_snd)).isClosedEmbedding_subtypeVal

namespace Smooth

variable (h : Smooth D F E p f)

include h in
omit [TopologicalSpace S] in
theorem inclusion_derivative (t : Cartesian p f) (v : E) :
    mfderiv IE ((IM).prod IX) (Subtype.val : Cartesian p f → M × X) t v =
      (realD E D («over» p f) t v,realD E F (forget p f) t v) :=
  DFunLike.congr_fun (mfderiv_prodMk ((h.left t).mdifferentiableAt (by simp))
    ((h.right t).mdifferentiableAt (by simp))) v

variable [IsManifold 𝓘(ℝ,E) ∞ (Cartesian p f)] [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]

include h in
omit [TopologicalSpace S] in
theorem immersion (t : Cartesian p f) :
    IsDiffImmersionAt IE ((IM).prod IX) (Subtype.val : Cartesian p f → M × X) t := by
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  intro v w he
  exact h.injection t ((h.inclusion_derivative t v).symm.trans (he.trans
    (h.inclusion_derivative t w)))

include h in
theorem range_inclusion [FiniteDimensional ℝ E]
    (hp : ContMDiff IM IS ∞ p) (hf : ContMDiff IX IS ∞ f)
    (t : Cartesian p f) (hs : Function.Surjective (realD F B f t.val.2))
    (hr : Module.finrank ℝ E + Module.finrank ℝ B =
      Module.finrank ℝ D + Module.finrank ℝ F) (v : D) (w : F) :
    (∃! a : E, mfderiv IE ((IM).prod IX) (Subtype.val : Cartesian p f → M × X) t a = (v,w)) ↔
      realD D B p t.val.1 v = realD F B f t.val.2 w := by
  let e := h.tangent hp hf t hs hr
  have d (z : E) :
      mfderiv IE ((IM).prod IX) (Subtype.val : Cartesian p f → M × X) t z = (e z).val :=
    h.inclusion_derivative t z
  constructor
  · rintro ⟨z,hz,_⟩
    have m := (e z).property
    rw [show (e z).val = (v,w) from (d z).symm.trans hz] at m
    exact (tangentPullback_iff _ _ _).mp m
  · intro he
    let z : tangentPullback (realD D B p t.val.1).toLinearMap (realD F B f t.val.2).toLinearMap :=
      ⟨(v,w),(tangentPullback_iff _ _ _).mpr he⟩
    refine ⟨e.symm z,(d _).trans (congrArg Subtype.val (e.apply_symm_apply z)),?_⟩
    intro a ha
    exact e.injective ((Subtype.ext ((d a).symm.trans ha) : e a = z).trans
      (e.apply_symm_apply z).symm)

end Smooth
end NonlinearBKNMorphism.Subfibrations.Cartesian
