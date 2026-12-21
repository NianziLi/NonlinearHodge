import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth lifts of families of infinitesimal actions

A finite set of evaluations separates a finite dimensional space of
functions, even on an infinite set. Choose a linear section of the map
onto its range and recover it from these evaluations. This gives a
fixed continuous linear reconstruction on a finite product, without
any need for effectiveness of the action.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.SmoothFrameLifts

open Filter
open scoped Manifold Topology ContDiff

variable {L E Y : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction of a function in U to a finite set. -/
def sample (U : Submodule ℝ (Y → E)) (t : Finset Y) : U →ₗ[ℝ] (t → E) where
  toFun f i := f.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A sample with minimal kernel has zero kernel. -/
theorem separating (U : Submodule ℝ (Y → E)) [FiniteDimensional ℝ U] :
    ∃ t : Finset Y, LinearMap.ker (sample U t) = ⊥ := by
  classical
  let d := fun t : Finset Y => Module.finrank ℝ (LinearMap.ker (sample U t))
  obtain ⟨t,heq⟩ := Nat.sInf_mem (Set.range_nonempty d)
  have ht (u : Finset Y) : d t ≤ d u := heq.le.trans (Nat.sInf_le (Set.mem_range_self u))
  refine ⟨t,eq_bot_iff.mpr ?_⟩
  intro f hf
  change f = 0
  apply Subtype.ext
  funext y
  have hle : LinearMap.ker (sample U (insert y t)) ≤ LinearMap.ker (sample U t) := by
    intro g hg
    apply LinearMap.mem_ker.mpr
    funext i
    exact congrFun (LinearMap.mem_ker.mp hg) ⟨i.val,Finset.mem_insert_of_mem i.property⟩
  have he := Submodule.eq_of_le_of_finrank_le hle (ht (insert y t))
  rw [← he] at hf
  exact congrFun (LinearMap.mem_ker.mp hf) ⟨y,Finset.mem_insert_self _ _⟩

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ E]

/-- A continuous linear map out of the sample space lifts every member
of the range. The finite sample and this map depend only on T. -/
theorem reconstruct (T : L →ₗ[ℝ] (Y → E)) :
    ∃ (t : Finset Y) (R : (t → E) →L[ℝ] L),
      ∀ f ∈ LinearMap.range T, f = T (R fun i => f i.val) := by
  obtain ⟨t,ht⟩ := separating (LinearMap.range T)
  obtain ⟨g,hg⟩ := (sample (LinearMap.range T) t).exists_leftInverse_of_injective ht
  obtain ⟨k,hk⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  refine ⟨t,(k.comp g).toContinuousLinearMap,?_⟩
  intro f hf
  let q : LinearMap.range T := ⟨f,hf⟩
  have he : g (sample (LinearMap.range T) t q) = q := DFunLike.congr_fun hg q
  change q.val = T (k (g (sample (LinearMap.range T) t q)))
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hk q).symm

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]

/-- Smoothness at each fixed point of the reference fiber gives a
single smooth germ of lifts through any finite-dimensional action. -/
theorem exists_lift (T : L →ₗ[ℝ] (Y → E)) (X : S → Y → E) (s : S)
    (hr : ∀ᶠ r in 𝓝 s, X r ∈ LinearMap.range T)
    (hs : ∀ y, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ (fun r => X r y) s) :
    ∃ a : S → L, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,L) ∞ a s ∧ ∀ᶠ r in 𝓝 s, X r = T (a r) := by
  obtain ⟨t,R,h⟩ := reconstruct T
  let f : S → t → E := fun r i => X r i.val
  have hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,t → E) ∞ f s :=
    contMDiffAt_pi_module_iff.mpr fun i => hs i.val
  exact ⟨R ∘ f,R.contDiff.contMDiff.contMDiffAt.comp s hf,hr.mono fun r => h (X r)⟩

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.SmoothFrameLifts
