import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The coordinate test at a central fiber

A map over the base fixing the slice has identity differential on
vertical vectors. Its first component rules out every other vector
in the kernel. Apply the inverse function theorem in these coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Filter Set Topology
open scoped Manifold ContDiff

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {k : B × W → B × W} {p : B × W}

private theorem kernel (hd : DifferentiableAt ℝ k p)
    (h₁ : ∀ y, (k y).1 = y.1)
    (h₂ : ∀ᶠ w in 𝓝 p.2, k (p.1,w) = (p.1,w)) :
    Function.Injective (fderiv ℝ k p).toLinearMap := by
  let L := fderiv ℝ k p
  have hfst : (ContinuousLinearMap.fst ℝ B W).comp L = ContinuousLinearMap.fst ℝ B W :=
    (hasFDerivAt_fst.comp p hd.hasFDerivAt).unique
      (hasFDerivAt_fst.congr_of_eventuallyEq (Eventually.of_forall h₁))
  have hin : L.comp (ContinuousLinearMap.inr ℝ B W) = ContinuousLinearMap.inr ℝ B W :=
    (hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).unique
      ((hasFDerivAt_prodMk_right p.1 p.2).congr_of_eventuallyEq h₂)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change L v = 0 at hv
  have hz : (L v).1 = v.1 := DFunLike.congr_fun hfst v
  rw [hv] at hz
  have hh : L (0,v.2) = (0,v.2) := DFunLike.congr_fun hin v.2
  have he : (0,v.2) = v := Prod.ext hz rfl
  rwa [he,hv,eq_comm] at hh

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ W]

private theorem inverse {good : B × W → Prop}
    (hk : ∀ᶠ y in 𝓝 p, good y ∧ ContDiffAt ℝ ∞ k y)
    (h₁ : ∀ y, (k y).1 = y.1)
    (h₂ : ∀ᶠ w in 𝓝 p.2, k (p.1,w) = (p.1,w)) :
    ∃ e : OpenPartialHomeomorph (B × W) (B × W), p ∈ e.source ∧
      ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ e.symm e.target ∧
      (∀ y ∈ e.source, good y) ∧ ⇑e = k := by
  let _ := FiniteDimensional.completeSpace ℝ (B × W)
  have h := hk.self_of_nhds.2
  have hd := h.differentiableAt (by simp)
  have hj := kernel hd h₁ h₂
  let E := (LinearEquiv.ofBijective (fderiv ℝ k p).toLinearMap
    ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩).toContinuousLinearEquiv
  have hE : HasFDerivAt k E.toContinuousLinearMap p := hd.hasFDerivAt
  have hi : (fderiv ℝ k p).IsInvertible := ⟨E,rfl⟩
  obtain ⟨U,hU,oU,hp⟩ := eventually_nhds_iff.mp
    (hk.and ((h.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds))
  let e := (h.toOpenPartialHomeomorph k hE (by simp)).restrOpen U oU
  have hr (y) (hy : y ∈ e.source) : ContDiffAt ℝ ∞ e y := (hU y hy.2).1.2
  refine ⟨e,⟨h.mem_toOpenPartialHomeomorph_source hE (by simp),hp⟩,
    fun y hy => (hr y hy).contMDiffAt.contMDiffWithinAt,?_,fun y hy => (hU y hy.2).1.1,rfl⟩
  intro a ha
  have hy := e.map_target ha
  have he := hr _ hy
  obtain ⟨E',hE'⟩ := (hU (e.symm a) hy.2).2
  have hd' : HasFDerivAt e E'.toContinuousLinearMap (e.symm a) := by
    rw [hE']
    exact (he.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm ha hd' he).contMDiffAt.contMDiffWithinAt

variable {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
  [ChartedSpace (B × W) T] [ChartedSpace (B × W) Z]

theorem coordinate_test {H : T → Z} {x : T}
    (c : OpenPartialHomeomorph T (B × W)) (d : OpenPartialHomeomorph Z (B × W))
    (hc : x ∈ c.source)
    (hc₁ : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c c.source)
    (hc₂ : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c.symm c.target)
    (hd₁ : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ d d.source)
    (hd₂ : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ d.symm d.target)
    (hk : ∀ᶠ y in 𝓝 (c x), (k y ∈ d.target ∧ H (c.symm y) = d.symm (k y)) ∧
      ContDiffAt ℝ ∞ k y)
    (h₁ : ∀ y, (k y).1 = y.1)
    (h₂ : ∀ᶠ w in 𝓝 (c x).2, k ((c x).1,w) = ((c x).1,w)) :
    IsLocalDiffeomorphAt 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ H x := by
  obtain ⟨e,he,hf,hi,hgood,eq⟩ := inverse hk h₁ h₂
  let b := e.trans d.symm
  let a := c.trans b
  have ha : x ∈ a.source := ⟨hc,he,by
    change e (c x) ∈ d.target
    rw [eq]
    exact (hgood _ he).1⟩
  have hb : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ b b.source :=
    hd₂.comp (hf.mono inter_subset_left) inter_subset_right
  have hb' : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ b.symm b.target :=
    hi.comp (hd₁.mono inter_subset_left) inter_subset_right
  refine ⟨{ toPartialEquiv := a.toPartialEquiv
            open_source := a.open_source
            open_target := a.open_target
            contMDiffOn_toFun := hb.comp (hc₁.mono inter_subset_left) inter_subset_right
            contMDiffOn_invFun := hc₂.comp (hb'.mono inter_subset_left) inter_subset_right },
          ha,?_⟩
  intro y hy
  change y ∈ a.source at hy
  change H y = d.symm (e (c y))
  rw [eq,← (hgood (c y) hy.2.1).2,c.left_inv hy.1]

end NonlinearBKNMorphism.Subfibrations.ProperBundle

