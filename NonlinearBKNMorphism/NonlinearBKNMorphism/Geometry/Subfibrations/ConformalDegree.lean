import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import NonlinearBKNMorphism.Cohomology.Sections.MetricRatio
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Conformal variation of a Hermitian degree

The unitary contraction rescales by the inverse square of the length
factor, while the volume rescales by its real dimension power.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Conformal

open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "n₀" => Module.finrank ℂ B
local notation "I₀" => baseComplex B S

variable {G : Subfibrations.TwoForm B S}
  (hG : Subfibrations.Hermitian (baseComplex B S) G) {r : S → ℝ}
  (hr : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r) (hp : ∀ s, 0 < r s)

def change (G : Subfibrations.TwoForm B S) (r : S → ℝ) : Subfibrations.TwoForm B S :=
  fun s => (r s)^2 • G s

include hG hr hp

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem hermitian : Subfibrations.Hermitian (I₀) (change G r) := by
  refine ⟨?_,?_,?_⟩
  · intro k p U ho h
    have hc : ContDiffOn ℝ ∞ (r ∘ p) U :=
      contMDiffOn_iff_contDiffOn.mp (hr.comp_contMDiffOn h)
    exact (hc.pow 2).smul (hG.1 p U ho h)
  · intro s v w
    exact congrArg ((r s)^2 * ·) (hG.2.1 s v w)
  · intro z hz
    exact mul_pos (pow_pos (hp z.1) 2) (hG.2.2 z hz)

local notation "g₀" => baseMetric G hG
local notation "h₁" => hermitian hG hr hp
local notation "g₁" => baseMetric (change G r) (h₁)
local notation "e₀" => unitaryFrame G hG
local notation "e₁" => unitaryFrame (change G r) (h₁)

open private gram from NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

theorem ratio_eq (s : S) :
    (g₀).ratio (g₁) (Module.finBasis ℝ B) n₀ s = (r s ^ 2) ^ n₀ := by
  let b := Module.finBasis ℝ B
  have hm : LinearMap.BilinForm.toMatrix b (gram (g₁) s s) =
      (r s)^2 • LinearMap.BilinForm.toMatrix b (gram (g₀) s s) := by
    ext i j
    rw [Matrix.smul_apply,LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hd : (g₁).density b n₀ s s = (r s ^ 2) ^ n₀ * (g₀).density b n₀ s s := by
    have hdim : Fintype.card (Fin (Module.finrank ℝ B)) = n₀ * 2 := by
      rw [Fintype.card_fin, ← Module.finrank_mul_finrank ℝ ℂ B,
        Complex.finrank_real_complex,mul_comm]
    unfold MetricTensor.density
    rw [hm,Matrix.det_smul,hdim,pow_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg (sq_nonneg _) _)]
    ring
  exact (div_eq_iff ((g₀).density_pos b n₀ s s (mem_chart_source B s)).ne').mpr hd

theorem contraction_eq (s : S) (A : LinearMap.BilinForm ℝ B) (ha : A.IsAlt) :
    (r s)^2 * contraction ((e₁) s) (fun a b => A a b) =
      contraction ((e₀) s) (fun a b => A a b) := by
  let e (x : S) := ((e₁) x).map
    (LinearEquiv.smulOfNeZero ℂ B (r x : ℂ) (by exact_mod_cast (hp x).ne'))
  have he (x : S) (i : Fin n₀) : e x i = r x • (e₁) x i := by
    rw [← IsScalarTower.algebraMap_smul ℂ (r x)]
    rfl
  have hR (x : S) (i : Fin n₀ ⊕ Fin n₀) :
      realFrame (e x) i = r x • realFrame ((e₁) x) i := by
    cases i <;> simp only [realFrame,Sum.elim_inl,Sum.elim_inr,he,smul_comm Complex.I (r x)]
  have hu : Unitary G e := by
    intro x i j
    change (g₀).form x (realFrame (e x) i) (realFrame (e x) j) = _
    simp only [hR,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq]
    exact unitaryFrame_spec _ (h₁) x i j
  rw [← unitary_contraction hG hu (unitaryFrame_spec G hG) s A ha]
  unfold contraction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [he,smul_comm Complex.I (r s),map_smul,LinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

theorem integral_contraction (A : S → LinearMap.BilinForm ℝ B) (ha : ∀ s, (A s).IsAlt)
    (hn : 0 < n₀) :
    (∫ s, contraction ((e₁) s) (fun a b => A s a b) / (n₀ : ℝ)
      ∂wedgeVolume (change G r) (h₁)) =
    ∫ s, (r s ^ 2) ^ (n₀-1) * (contraction ((e₀) s) (fun a b => A s a b) / (n₀ : ℝ))
      ∂wedgeVolume G hG := by
  rw [wedgeVolume_eq_metric,wedgeVolume_eq_metric,(g₀).integral_ratio]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hpow : (r s ^ 2)^n₀ = (r s ^ 2)^(n₀-1) * (r s ^ 2) := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  dsimp only
  rw [ratio_eq hG hr hp, ← contraction_eq hG hr hp s _ (ha s),hpow]
  ring


omit hG hr hp [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology S] in
/-- If the density is nonzero at one point, a smooth positive weight
supported there up to its constant term changes the integral. -/
theorem exists_weight [T2Space S] [CompactSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (f : S → ℝ) (hf : Continuous f)
    (s : S) (hs : f s ≠ 0) (d : ℕ) (hd : 0 < d) :
    ∃ r : S → ℝ, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r ∧ (∀ x, 0 < r x) ∧
      (∫ x, (r x ^ 2)^d * f x ∂μ) ≠ ∫ x, f x ∂μ := by
  let U := {x | 0 < f s * f x}
  have hu : IsOpen U := isOpen_lt continuous_const (continuous_const.mul hf)
  have hm : s ∈ U := mul_self_pos.mpr hs
  obtain ⟨χ,hz,ho,hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,B) (n := ⊤)
      hu.isClosed_compl (isClosed_singleton (x := s)) (by simpa using hm)
  let u : S → ℝ := fun x => 1 + χ x
  have hr' : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ u := contMDiff_const.add χ.contMDiff
  have hu' (x : S) : 1 ≤ u x := le_add_of_nonneg_right (hb x).1
  refine ⟨u,hr',fun x => lt_of_lt_of_le zero_lt_one (hu' x),?_⟩
  let g := fun x => (u x ^ 2)^d * f x
  have hg : Continuous g := ((hr'.continuous.pow 2).pow d).mul hf
  let w := fun x => f s * (g x - f x)
  have hw : Continuous w := continuous_const.mul (hg.sub hf)
  have eq (x : S) : w x = ((u x ^ 2)^d - 1) * (f s * f x) := by
    unfold w g
    ring
  have hn : 0 ≤ w := by
    intro x
    rw [eq]
    by_cases hx : x ∈ U
    · exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (one_le_pow₀ (hu' x)))) (le_of_lt hx)
    · simp only [u,hz.self_of_nhdsSet x hx,add_zero,one_pow,sub_self,zero_mul,Pi.zero_apply,le_refl]
  have hv : w s ≠ 0 := by
    rw [eq]
    have h1 : 1 < u s := by
      rw [show u s = 1 + χ s from rfl,ho.self_of_nhdsSet s (mem_singleton s)]
      norm_num
    exact (mul_pos (sub_pos.mpr (one_lt_pow₀ (one_lt_pow₀ h1 (by decide)) hd.ne')) hm).ne'
  have h := hw.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := μ) (HasCompactSupport.of_compactSpace _) hn hv
  intro he
  change (∫ x, g x ∂μ) = _ at he
  unfold w at h
  rw [integral_const_mul,integral_sub
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),he,
    sub_self,mul_zero] at h
  exact lt_irrefl _ h


omit hr hp in
/-- A sign-preserving perturbation on an open set detects an alternating
form whose trace has zero integral but does not vanish everywhere. -/
theorem exists_change [T2Space S] [CompactSpace S]
    (A : S → LinearMap.BilinForm ℝ B) (ha : ∀ s, (A s).IsAlt) (hn : 1 < n₀)
    (hf : Continuous (fun s => contraction ((e₀) s) (fun a b => A s a b)))
    (s : S) (hs : contraction ((e₀) s) (fun a b => A s a b) ≠ 0)
    (hz : (∫ s, contraction ((e₀) s) (fun a b => A s a b) / (n₀ : ℝ) ∂wedgeVolume G hG) = 0) :
    ∃ (r : S → ℝ) (hr : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r) (hp : ∀ x, 0 < r x),
      (∫ s, contraction (unitaryFrame (change G r) (hermitian hG hr hp) s)
        (fun a b => A s a b) / (n₀ : ℝ) ∂wedgeVolume (change G r) (hermitian hG hr hp)) ≠ 0 := by
  have hi : IsLocallyFiniteMeasure (wedgeVolume G hG) := by
    rw [wedgeVolume_eq_metric]
    exact (g₀).locallyFinite _ _
  have ho : (wedgeVolume G hG).IsOpenPosMeasure := by
    rw [wedgeVolume_eq_metric]
    exact (g₀).openPos _ _
  have hd : 0 < n₀ := lt_trans zero_lt_one hn
  obtain ⟨r,hc,hrp,he⟩ := exists_weight (B := B) (wedgeVolume G hG)
    _ (hf.div_const (n₀ : ℝ)) s (div_ne_zero hs (by positivity)) (n₀ - 1) (Nat.sub_pos_of_lt hn)
  refine ⟨r,hc,hrp,?_⟩
  rw [integral_contraction hG hc hrp A ha hd, ← hz]
  exact he

end NonlinearBKNMorphism.Bochner.Conformal
