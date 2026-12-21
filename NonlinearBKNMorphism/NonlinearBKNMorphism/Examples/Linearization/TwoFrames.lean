module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.SmoothBundle
public import NonlinearBKNMorphism.Examples.Linearization.RankOne

/-!
# A two-frame test of descent

Two unitary frames of the Euclidean line differ by -1. This checks the
nonlinear transition equations and the induced linear bundle on a
nonempty overlap, with a nonzero Higgs field.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology InnerProduct ComplexConjugate Manifold ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric.RankOne

def sign (i j : Bool) : ℂ := if i = j then 1 else -1

lemma sign_comp (i j k : Bool) : sign j k * sign i j = sign i k := by
  cases i <;> cases j <;> cases k <;> simp [sign]

lemma overlap (s : ℂ) (i j : Bool) :
    line.ChangeAt line id (coeff (sign i j)) s := by
  constructor
  · exact differentiableAt_id
  · exact coeff_regular _ _
  · exact mul_zero _
  · intro a b
    change (inner ℂ (fderiv ℝ (fun z : ℂ => sign i j * z) 0 a)
      (fderiv ℝ (fun z : ℂ => sign i j * z) 0 b)).re = (inner ℂ a b).re
    rw [fiber_deriv, fiber_deriv]
    by_cases he : i = j <;> simp [sign, he]
  · intro v
    apply Eventually.of_forall
    intro z
    rw [coeff_base]
    simp [line, act, coeff_deriv]
  · intro v
    apply Eventually.of_forall
    intro z
    rw [(hasFDerivAt_id (𝕜 := ℂ) s).fderiv]
    change v * (sign i j * z) = fderiv ℝ (coeff (sign i j)) (s,z) (0,v * z)
    rw [coeff_deriv]
    ring
  · intro v
    apply Eventually.of_forall
    intro z
    rw [(hasFDerivAt_id (𝕜 := ℂ) s).fderiv]
    change conj v * (sign i j * z) =
      fderiv ℝ (coeff (sign i j)) (s,z) (0,conj v * z)
    rw [coeff_deriv]
    ring

def twoFrames : AdaptedAtlas ℂ Bool ℂ ℂ where
  baseChart _ := OpenPartialHomeomorph.refl ℂ
  indexAt _ := false
  covers _ := Set.mem_univ _
  data _ := line
  adapted _ t _ := adapted t
  change i j := coeff (sign i j)
  overlap i j x _ _ := overlap x i j
  identity i _ _ := Eventually.of_forall fun z => by simp [coeff, sign]
  cocycle i j k _ _ _ _ := Eventually.of_forall fun z => by
    simp only [coeff, ← mul_assoc, sign_comp]

theorem smooth : twoFrames.Smooth := by
  constructor
  · intro i
    exact contMDiff_id.contMDiffOn
  · intro i j x _ _
    change ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => sign i j * p.2) (x,0)
    fun_prop

theorem smooth_vector_bundle :
    ContMDiffVectorBundle ∞ ℂ twoFrames.realBundle.Fiber 𝓘(ℝ,ℂ) :=
  twoFrames.smooth_bundle smooth

theorem descended : twoFrames.LinearHarmonic := by
  apply twoFrames.hE_harmonic
  · exact fun _ s _ => higgs_flat s
  · exact fun _ s _ => ⟨fun v w => (flat s v w).2, nonlinear_higgs s⟩

theorem frame_nontrivial (s : ℂ) :
    twoFrames.verticalBundle.coordChange false true s 1 = -1 := by
  change jet (coeff (-1)) s 1 = -1
  rw [jet_eq (coeff_regular s (-1)), coeff_deriv]
  simp

end NonlinearBKNMorphism.HarmonicMetric.RankOne
