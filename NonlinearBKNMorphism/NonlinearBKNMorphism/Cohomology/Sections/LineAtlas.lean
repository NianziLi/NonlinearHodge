import NonlinearBKNMorphism.Cohomology.Sections.ChernCurrent

/-!
# Holomorphic frames for the line bundle in Remark 3.13

A line bundle is presented by a holomorphic scalar cocycle. In the frame
indexed by i the squared length of eᵢ is hᵢ and the connection one-form
is ∂ log hᵢ. We use actual real derivatives on the manifold and on plots.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology Set Coupling.Global
open scoped Manifold ContDiff ComplexConjugate

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]

local notation "R" => 𝓘(ℝ,B)
local notation "Z" => 𝓘(ℝ,ℂ)

/-- Holomorphicity of a scalar function tested on its real differential. -/
def Regular (f : S → ℂ) (s : S) :=
  ContMDiffAt R Z ∞ f s ∧ ∀ v : B, D B ℂ f s (I • v) = I * D B ℂ f s v

/-- The transition functions have convention eⱼ = gᵢⱼ eᵢ. -/
structure Atlas (B S : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S] where
  U : S → Set S
  opened : ∀ i, IsOpen (U i)
  center : ∀ i, i ∈ U i
  g : S → S → S → ℂ
  reg : ∀ i j s, s ∈ U i → s ∈ U j → Regular (B := B) (g i j) s
  diag : ∀ i s, s ∈ U i → g i i s = 1
  cocycle : ∀ i j k s, s ∈ U i → s ∈ U j → s ∈ U k → g i j s * g j k s = g i k s
  h : S → S → ℝ
  pos : ∀ i s, s ∈ U i → 0 < h i s
  smooth : ∀ i s, s ∈ U i → ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (h i) s
  metric : ∀ i j s, s ∈ U i → s ∈ U j → h j s = h i s * ‖g i j s‖ ^ 2

variable {L : Atlas B S}

/-- A holomorphic section in scalar coordinates. -/
structure Section (L : Atlas B S) where
  f : S → S → ℂ
  reg : ∀ i s, s ∈ L.U i → Regular (B := B) (f i) s
  glue : ∀ i j s, s ∈ L.U i → s ∈ L.U j → f i s = L.g i j s * f j s

def rotation : B →L[ℝ] B := I • (ContinuousLinearMap.id ℝ B)

/-- Chern connection form h⁻¹ ∂h in a holomorphic frame. -/
def Atlas.A (L : Atlas B S) (i s : S) : B →L[ℝ] ℂ :=
  let d := ofRealCLM.comp (D B ℝ (L.h i) s)
  (2 * (L.h i s : ℂ))⁻¹ • (d - I • d.comp rotation)

theorem Atlas.A_apply (L : Atlas B S) (i s : S) (v : B) :
    L.A i s v = (D B ℝ (L.h i) s v - I * D B ℝ (L.h i) s (I • v)) / (2 * (L.h i s : ℂ)) := by
  rw [div_eq_inv_mul]
  rfl

theorem Atlas.A_complex (L : Atlas B S) (i s : S) (v : B) :
    L.A i s (I • v) = I * L.A i s v := by
  rw [L.A_apply,L.A_apply,smul_smul,I_mul_I,neg_one_smul,map_neg,ofReal_neg,
    ← mul_div_assoc,mul_sub,← mul_assoc,I_mul_I]
  ring

theorem Atlas.compatible (L : Atlas B S) (i s : S) (hi : s ∈ L.U i) (v : B) :
    D B ℝ (L.h i) s v = 2 * L.h i s * (L.A i s v).re := by
  rw [L.A_apply,← ofReal_ofNat,← ofReal_mul]
  simp [-ofReal_mul,-ofReal_ofNat]
  have hp := L.pos i s hi
  field_simp

def Section.du (u : Section L) (i s : S) : B →L[ℝ] ℂ :=
  D B ℂ (u.f i) s + u.f i s • L.A i s

theorem Section.du_apply (u : Section L) (i s : S) (v : B) :
    u.du i s v = D B ℂ (u.f i) s v + u.f i s * L.A i s v := rfl

theorem Section.du_complex (u : Section L) (i s : S) (hi : s ∈ L.U i) (v : B) :
    u.du i s (I • v) = I * u.du i s v := by
  rw [du_apply,du_apply,(u.reg i s hi).2,L.A_complex]
  ring

theorem length_derivative {i s : S} (hi : s ∈ L.U i) (f : S → ℂ)
    (hf : ContMDiffAt R Z ∞ f s) (v : B) :
    D B ℝ (fun x => L.h i x * ‖f x‖ ^ 2) s v =
      2 * L.h i s * (conj (f s) * (D B ℂ f s v + f s * L.A i s v)).re := by
  have hs := (hf.mdifferentiableAt (by decide)).hasMFDerivAt
  have ht := ((L.smooth i s hi).mdifferentiableAt (by decide)).hasMFDerivAt
  have hc := (conjCLE.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp s hs).mul hs
  have hd := ht.mul (reCLM.hasFDerivAt.hasMFDerivAt.comp s hc)
  have eq : (fun x => L.h i x * ‖f x‖ ^ 2) =
      L.h i * ((⇑reCLM) ∘ ((⇑conjCLE ∘ f) * f)) := by
    funext x
    simp [Complex.sq_norm,Complex.normSq_apply]
  rw [eq]
  have hx := DFunLike.congr_fun hd.mfderiv v
  change D B ℝ (L.h i * ((⇑reCLM) ∘ ((⇑conjCLE ∘ f) * f))) s v =
      L.h i s * (conj (f s) * D B ℂ f s v + f s * conj (D B ℂ f s v)).re +
      (conj (f s) * f s).re * D B ℝ (L.h i) s v at hx
  rw [hx,L.compatible i s hi]
  simp
  ring

theorem Atlas.g_ne (L : Atlas B S) {i j s : S} (hi : s ∈ L.U i) (hj : s ∈ L.U j) :
    L.g i j s ≠ 0 := by
  intro hg
  have h := L.cocycle i j i s hi hj hi
  rw [hg,zero_mul,L.diag i s hi] at h
  exact zero_ne_one h

theorem Atlas.transition_real (L : Atlas B S) {i j s : S} (hi : s ∈ L.U i) (hj : s ∈ L.U j)
    (v : B) :
    (conj (L.g i j s) * (D B ℂ (L.g i j) s v + L.g i j s * L.A i s v)).re =
      (conj (L.g i j s) * (L.g i j s * L.A j s v)).re := by
  have eq : (fun x => L.h i x * ‖L.g i j x‖ ^ 2) =ᶠ[𝓝 s] L.h j := by
    filter_upwards [(L.opened i).mem_nhds hi,(L.opened j).mem_nhds hj] with y hy hz
    exact (L.metric i j y hy hz).symm
  have ed : D B ℝ (fun x => L.h i x * ‖L.g i j x‖ ^ 2) s v = D B ℝ (L.h j) s v :=
    DFunLike.congr_fun (eq.mfderiv_eq (I := R) (I' := 𝓘(ℝ,ℝ))) v
  rw [length_derivative hi _ (L.reg i j s hi hj).1,L.compatible j s hj,L.metric i j s hi hj] at ed
  apply mul_left_cancel₀ (show 2 * L.h i s ≠ 0 from mul_ne_zero two_ne_zero (L.pos i s hi).ne')
  rw [ed,← mul_assoc (conj _),mul_comm (conj _),mul_conj,← Complex.sq_norm,mul_re,ofReal_re,ofReal_im]
  ring

theorem Atlas.transition (L : Atlas B S) {i j s : S} (hi : s ∈ L.U i) (hj : s ∈ L.U j)
    (v : B) : D B ℂ (L.g i j) s v + L.g i j s * L.A i s v = L.g i j s * L.A j s v := by
  apply mul_left_cancel₀ (show conj (L.g i j s) ≠ 0 by simpa using L.g_ne hi hj)
  apply Complex.ext (L.transition_real hi hj v)
  have ht := L.transition_real hi hj (I • v)
  rw [(L.reg i j s hi hj).2,L.A_complex,L.A_complex,
    mul_left_comm _ I,← mul_add,mul_left_comm _ I,mul_left_comm (L.g i j s) I,
    mul_left_comm _ I,I_mul_re,I_mul_re] at ht
  exact neg_injective ht

namespace Section

variable (u : Section L)

theorem du_glue {i j s : S} (hi : s ∈ L.U i) (hj : s ∈ L.U j) (v : B) :
    u.du i s v = L.g i j s * u.du j s v := by
  have eq : u.f i =ᶠ[𝓝 s] L.g i j * u.f j := by
    filter_upwards [(L.opened i).mem_nhds hi,(L.opened j).mem_nhds hj] with y hy hz
    exact u.glue i j y hy hz
  have hg := ((L.reg i j s hi hj).1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hf := ((u.reg j s hj).1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hh := eq.mfderiv_eq (I := R) (I' := Z)
  rw [(hg.mul hf).mfderiv] at hh
  have ht : D B ℂ (u.f i) s v = L.g i j s * D B ℂ (u.f j) s v +
      u.f j s * D B ℂ (L.g i j) s v := DFunLike.congr_fun hh v
  rw [du_apply,du_apply,ht,u.glue i j s hi hj]
  linear_combination u.f j s * L.transition hi hj v

def lengthSq (s : S) : ℝ := L.h s s * ‖u.f s s‖ ^ 2

theorem length_eq {i s : S} (hi : s ∈ L.U i) :
    u.lengthSq s = L.h i s * ‖u.f i s‖ ^ 2 := by
  rw [lengthSq,L.metric i s s hi (L.center s),u.glue i s s hi (L.center s),norm_mul,mul_pow]
  ring

theorem length_local {i s : S} (hi : s ∈ L.U i) :
    u.lengthSq =ᶠ[𝓝 s] fun y => L.h i y * ‖u.f i y‖ ^ 2 := by
  filter_upwards [(L.opened i).mem_nhds hi] with y hy
  exact u.length_eq hy

theorem length_continuous : Continuous u.lengthSq := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact ((L.smooth s s (L.center s)).continuousAt.mul
    (((u.reg s s (L.center s)).1.continuousAt.norm).pow 2)).congr
      (u.length_local (L.center s)).symm

theorem pairing {i j s : S} (hi : s ∈ L.U i) (hj : s ∈ L.U j) {a b c d : ℂ}
    (h : a = L.g i j s * c) (k : b = L.g i j s * d) :
    L.h i s * (conj a * b).im = L.h j s * (conj c * d).im := by
  rw [h,k,L.metric i j s hi hj]
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

def η (s : S) := currentAt (L.h s s) (u.f s s) (u.du s s)

theorem η_eq {i s : S} (hi : s ∈ L.U i) :
    u.η s = currentAt (L.h i s) (u.f i s) (u.du i s) := by
  ext v
  exact pairing (L.center s) hi (u.glue s i s (L.center s) hi)
    (u.du_glue (L.center s) hi v)

def β (α : Subfibrations.TwoForm B S) : Subfibrations.TwoForm B S := fun s =>
  (2 * L.h s s) • plane.compContinuousLinearMap (u.du s s) -
    (2 * Real.pi * u.lengthSq s) • val α s

theorem β_eq (α : Subfibrations.TwoForm B S) {i s : S} (hi : s ∈ L.U i) (v w : B) :
    val (u.β α) s ![v,w] =
      2 * L.h i s * (conj (u.du i s v) * u.du i s w).im -
        2 * Real.pi * u.lengthSq s * val α s ![v,w] := by
  change 2 * L.h s s * (plane.compContinuousLinearMap (u.du s s) ![v,w]) - _ = _
  rw [plane_comp,mul_assoc,pairing (L.center s) hi (u.du_glue (L.center s) hi v)
    (u.du_glue (L.center s) hi w),← mul_assoc]
  rfl

end Section

end NonlinearBKNMorphism.Bochner.Line
