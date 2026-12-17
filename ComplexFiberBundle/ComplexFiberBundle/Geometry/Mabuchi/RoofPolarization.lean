import ComplexFiberBundle.Geometry.Mabuchi.RoofDensity
import ComplexFiberBundle.Geometry.Mabuchi.RoofInterpolation
import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

noncomputable section
open Set
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

private lemma half_order (A Ω P N : Bilinear n)
    (ha : RoofSemi A) (hΩ : RoofSemi Ω) (hp : RoofSemi P) (hn : RoofSemi N)
    (he : P + N = Ω + Ω) (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    |volumeCoefficient (A + s • P)| ≤ volumeCoefficient (Ω + A) := by
  have h₁ : RoofSemi (A + s • P) := by
    refine ⟨fun x => ?_,fun x y => ?_,fun x => add_nonneg (ha.nonneg x)
      (mul_nonneg hs.1 (hp.nonneg x))⟩
    · simp [ha.alt,hp.alt]
    · simp [ha.inv,hp.inv]
  have h₂ : RoofSemi (Ω + A) := by
    refine ⟨fun x => ?_,fun x y => ?_,fun x => add_nonneg (hΩ.nonneg x) (ha.nonneg x)⟩
    · simp [hΩ.alt,ha.alt]
    · simp [hΩ.inv,ha.inv]
  rw [abs_of_nonneg h₁.volume_nonneg]
  apply h₁.mono h₂
  intro x
  have hh := DFunLike.congr_fun (DFunLike.congr_fun he x) (Complex.I • x)
  simp only [add_apply,smul_apply,smul_eq_mul] at hh ⊢
  linarith only [hh,hn.nonneg x,mul_le_mul_of_nonneg_right hs.2 (hp.nonneg x)]

private lemma signed_identity (L : Bilinear n →L[ℝ] ℝ) (P N H : Bilinear n)
    {r : ℝ} (he : P - N = r • H) : L P - L N = r * L H := by
  calc
    _ = L (P - N) := (L.map_sub P N).symm
    _ = L (r • H) := congrArg L he
    _ = r * L H := L.map_smul r H

private lemma signed_bound {p q x r K M : ℝ} (hr : 0 < r) (he : p - q = r * x)
    (hp : |p| ≤ K*M) (hn : |q| ≤ K*M) : |x| ≤ 2*K/r * M := by
  have h : |p - q| ≤ 2 * (K * M) := by
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith
  rw [he,abs_mul,abs_of_pos hr] at h
  apply le_trans (b := 2 * (K * M) / r)
  · exact (le_div_iff₀ hr).mpr (by rwa [mul_comm])
  · exact le_of_eq (by ring)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    {Ω : Forms n Y} {χ : Y → ℝ}

/-- The density derivative in the direction of a fixed smooth test is
controlled, uniformly in the variable Kähler form, by the augmented volume. -/
theorem test_density_bound_of_deformation (hΩ : Kahler Ω)
    (hχ : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∃ T : Forms n Y, Kahler T ∧
      ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, T c z a b = Ω c z a b + t * ddc χ c z a b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Forms n Y, Kahler A → ∀ (c : Patch n Y) z, z ∈ c.dom →
      |fderiv ℝ volumeCoefficient (A c z) (delta (χ ∘ c.param) z)| ≤
        K * volumeCoefficient (Ω c z + A c z) := by
  obtain ⟨r,hr,hr'⟩ := hχ
  obtain ⟨P,hP,hp⟩ := hr' r (abs_of_pos hr).le
  obtain ⟨N,hN,hn⟩ := hr' (-r) (by rw [abs_neg,abs_of_pos hr])
  obtain ⟨K,hK,h⟩ := volume_derivative_bound n
  refine ⟨2*K/r, by positivity, ?_⟩
  intro A hA c z hz
  have sem (F : Forms n Y) (hf : Kahler F) : RoofSemi (F c z) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := (hf.1 c).2.2 z hz
    exact RoofSemi.of_pos h₁ h₂ h₃
  have he : P c z + N c z = Ω c z + Ω c z := by
    ext a b
    simp only [add_apply,hp c z hz,hn c z hz]
    ring
  have hnP : N c z + P c z = Ω c z + Ω c z := by
    ext a b
    simp only [add_apply,hp c z hz,hn c z hz]
    ring
  have he' : P c z - N c z = r • delta (χ ∘ c.param) z := by
    ext a b
    simp only [sub_apply,smul_apply,smul_eq_mul,hp c z hz,hn c z hz,delta_apply,ddc]
    ring
  have hp' := h (A c z) (P c z) _
    (half_order _ _ _ _ (sem A hA) (sem Ω hΩ) (sem P hP) (sem N hN) he)
  have hn' := h (A c z) (N c z) _
    (half_order _ _ _ _ (sem A hA) (sem Ω hΩ) (sem N hN) (sem P hP) hnP)
  have heL := signed_identity (fderiv ℝ volumeCoefficient (A c z)) _ _ _ he'
  exact signed_bound hr heL hp' hn'

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
