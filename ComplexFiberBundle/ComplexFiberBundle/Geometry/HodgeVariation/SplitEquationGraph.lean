import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


theorem inverse_at_zero {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {f : E → E} (ho : f 0 = 0)
    (hs : ContDiffAt 𝕜 1 f 0) (hd : HasFDerivAt f (ContinuousLinearMap.id 𝕜 E) 0) :
    ∃ g : E → E, g 0 = 0 ∧ ContDiffAt 𝕜 1 g 0 ∧
      HasFDerivAt g (ContinuousLinearMap.id 𝕜 E) 0 ∧
      (∀ᶠ x in 𝓝 0, g (f x) = x) ∧ ∀ᶠ y in 𝓝 0, f (g y) = y := by
  let L := ContinuousLinearEquiv.refl 𝕜 E
  have h : HasFDerivAt f (L : E →L[𝕜] E) 0 := hd
  have ht := hs.hasStrictFDerivAt h one_ne_zero
  let g := ht.localInverse f L 0
  refine ⟨g,?_,?_,?_,ht.eventually_left_inverse,by simpa only [ho] using ht.eventually_right_inverse⟩
  · simpa only [ho] using ht.localInverse_apply_image
  · rw [← ho]
    exact hs.to_localInverse h one_ne_zero
  · have he := ht.to_localInverse.hasFDerivAt
    rw [ho] at he
    exact he

variable {E N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]

/-- Normal coordinates in a split complex Banach space. -/
structure Equation (F : E × N → N) : Prop where
  center : F 0 = 0
  smooth : ContDiffAt ℂ 1 F 0
  differential : HasFDerivAt F (ContinuousLinearMap.snd ℂ E N) 0

theorem graph {F : E × N → N} (h : Equation F) :
    ∃ φ : E → N, φ 0 = 0 ∧ ContDiffAt ℂ 1 φ 0 ∧ HasFDerivAt φ (0 : E →L[ℂ] N) 0 ∧
      (∀ᶠ y in 𝓝 0, F (y,φ y) = 0) ∧
      ∀ᶠ p in 𝓝 (0 : E × N), F p = 0 → p.2 = φ p.1 := by
  let f := fun p : E × N => (p.1,F p)
  have ho : f 0 = 0 := Prod.ext rfl h.center
  have hs : ContDiffAt ℂ 1 f 0 := contDiffAt_fst.prodMk h.smooth
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℂ (E × N)) 0 :=
    (hasFDerivAt_fst.prodMk h.differential)
  obtain ⟨g,hg,hs',hd',hl,hr⟩ := inverse_at_zero ho hs hd
  let ι := fun y : E => (y,(0 : N))
  have hι : ContDiffAt ℂ 1 ι 0 := contDiffAt_id.prodMk contDiffAt_const
  let φ := fun y => (g (ι y)).2
  have hg' : ContDiffAt ℂ 1 (g ∘ ι) 0 := hs'.comp (f := ι) 0 hι
  have di := (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).prodMk (hasFDerivAt_const (0 : N) 0)
  have hdg := (hd'.comp (f := ι) 0 di).snd
  refine ⟨φ,congrArg Prod.snd hg,hg'.snd,hdg,?_,?_⟩
  · filter_upwards [hι.continuousAt.eventually hr] with y hy
    have h₁ : (g (ι y)).1 = y := congrArg Prod.fst hy
    have h₂ : F (g (ι y)) = 0 := congrArg Prod.snd hy
    have he : (y,φ y) = g (ι y) := Prod.ext h₁.symm rfl
    rwa [he]
  · filter_upwards [hl] with p hp
    intro hf
    have he : f p = ι p.1 := Prod.ext rfl hf
    rw [he] at hp
    exact (congrArg Prod.snd hp).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice