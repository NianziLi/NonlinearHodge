import NonlinearBKNMorphism.Geometry.Vertical.AlongMaps
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothColumns

/-!
# The product rule for a moving bilinear form along a manifold map
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Native
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Topology Manifold ContDiff

set_option maxHeartbeats 800000

universe u v m n
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Type m} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {M : Type n} [TopologicalSpace M] [ChartedSpace T M] {x : M}

local notation "IT" => 𝓘(ℝ,T)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,ℂ)

/-- Use the model for a tangent space of a vector space. -/
def mder (a : M → E) (x : M) (v : T) : E := mfderiv IT IE a x v

theorem mder_apply {a : M → E} {K : M → E →L[ℝ] F}
    (hk : MDifferentiableAt IT 𝓘(ℝ,E →L[ℝ] F) K x)
    (ha : MDifferentiableAt IT IE a x) (v : T) :
    mder (fun t => K t (a t)) x v = K x (mder a x v) + (mder K x v) (a x) := by
  let J := fun t => (K t,a t)
  let R := fun p : (E →L[ℝ] F) × E => p.1 p.2
  have dj : MDifferentiableAt IT 𝓘(ℝ,(E →L[ℝ] F) × E) J x := hk.prodMk_space ha
  have ej : mfderiv IT 𝓘(ℝ,(E →L[ℝ] F) × E) J x =
      (mfderiv IT 𝓘(ℝ,E →L[ℝ] F) K x).prod (mfderiv IT IE a x) := by
    apply HasMFDerivAt.mfderiv
    exact ⟨dj.continuousAt,hk.hasMFDerivAt.2.prodMk ha.hasMFDerivAt.2⟩
  have dR := (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) E).hasFDerivAt
    (x := J x) |>.clm_apply (ContinuousLinearMap.snd ℝ (E →L[ℝ] F) E).hasFDerivAt
  have dr : MDifferentiableAt 𝓘(ℝ,(E →L[ℝ] F) × E) IF R (J x) :=
    dR.differentiableAt.mdifferentiableAt
  have de := mfderiv_comp x dr dj
  have hh : fderiv ℝ R (J x) = _ := dR.fderiv
  rw [mfderiv_eq_fderiv,hh,ej] at de
  exact DFunLike.congr_fun de v

variable [FiniteDimensional ℝ E]

def continuousPair (L : E →ₗ[ℝ] E →ₗ[ℝ] ℂ) : E →L[ℝ] E →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun a => (L a).toContinuousLinearMap
    map_add' := by intro a b; ext c; simp
    map_smul' := by intro r a; ext c; simp }

/-- Smoothness is tested on constant vectors only. -/
theorem moving_pair {g : U → E →ₗ[ℝ] E →ₗ[ℝ] ℂ} {u : M → U} {a b : M → E}
    (hg : ∀ c d, ContDiffAt ℝ ∞ (fun y => g y c d) (u x))
    (hu : MDifferentiableAt IT 𝓘(ℝ,U) u x)
    (ha : MDifferentiableAt IT IE a x) (hb : MDifferentiableAt IT IE b x) (v : T) :
    mder (fun t => g (u t) (a t) (b t)) x v =
      g (u x) (a x) (mder b x v) + (g (u x) (mder a x v) (b x) +
        fderiv ℝ (fun y => g y (a x) (b x)) (u x) (mder u x v)) := by
  let H := fun y => continuousPair (g y)
  have h : ContDiffAt ℝ ∞ H (u x) := by
    refine contDiffAt_clm_of_apply _ _ fun c => ?_
    exact contDiffAt_clm_of_apply _ _ fun d => hg c d
  have dh := (h.differentiableAt (by simp)).mdifferentiableAt.comp x hu
  have h₁ := mder_apply dh ha v
  have h₂ := mder_apply (dh.clm_apply ha) hb v
  have h₃ : mder (H ∘ u) x v = fderiv ℝ H (u x) (mder u x v) := by
    have e := mfderiv_comp x (h.differentiableAt (by simp)).mdifferentiableAt hu
    rw [mfderiv_eq_fderiv] at e
    exact DFunLike.congr_fun e v
  have h₄ : fderiv ℝ (fun y => g y (a x) (b x)) (u x) (mder u x v) =
      fderiv ℝ H (u x) (mder u x v) (a x) (b x) := by
    have d := (h.differentiableAt (by simp)).hasFDerivAt
    have e := ((d.clm_apply (hasFDerivAt_const (a x) (u x))).clm_apply
      (hasFDerivAt_const (b x) (u x))).fderiv
    change fderiv ℝ (fun y => g y (a x) (b x)) (u x) = _ at e
    rw [e]
    simp
  rw [h₃] at h₁
  rw [h₁] at h₂
  rw [h₄]
  exact h₂

end NonlinearBKNMorphism.Vertical.Native
