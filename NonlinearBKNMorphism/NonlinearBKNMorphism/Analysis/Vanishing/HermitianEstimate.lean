import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# Trace bound for complex-linear differentials

Projection onto the plane spanned by a vector and its rotation
uses each complex tangent direction once. In particular the operator
norm is bounded by the square root of the complex trace.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing

open Bochner Finset Coupling.Global
open scoped Manifold ContDiff

section Plane

variable {B : Type*} [AddCommGroup B] [Module ℝ B]
    (g : LinearMap.BilinForm ℝ B) (hp : ∀ z, z ≠ 0 → 0 < g z z)

include hp in
private theorem diagonal_nonneg (v : B) : 0 ≤ g v v := by
  by_cases h : v = 0
  · simp [h]
  exact (hp v h).le

include hp in
private theorem plane_bound (hs : ∀ v w, g v w = g w v) (v a b : B)
    (hab : g a b = 0) (he : g b b = g a a) :
    g v a ^ 2 + g v b ^ 2 ≤ g v v * g a a := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      by_contra h
      exact (hp b h).ne' (by simpa [ha] using he)
    simp [ha,hb]
  have h := diagonal_nonneg g hp (g a a • v - g v a • a - g v b • b)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hs a v,hs b v,hs b a,hab,he] at h
  apply le_of_mul_le_mul_left _ (hp a ha)
  linarith only [h]

end Plane

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "G" => baseMetric Ω hΩ
local notation "g" => MetricTensor.form (baseMetric Ω hΩ)
local notation "e" => unitaryFrame Ω hΩ

private theorem projection (t : S) (v a : B) :
    g t v a ^ 2 + g t v (Complex.I • a) ^ 2 ≤ g t v v * g t a a := by
  apply plane_bound _ ((G).pos t) ((G).symm t)
  · let M := Graphs.Hamiltonian.bilinear (val Ω t)
    change M a (Complex.I • Complex.I • a) = 0
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    exact neg_eq_zero.mpr ((val Ω t).map_eq_zero_of_eq ![a,a] (i := 0) (j := 1) rfl (by decide))
  · exact hΩ.2.1 t a (Complex.I • a)

theorem metric_le_trace (s t : S) (L : B →L[ℝ] B)
    (hL : ∀ v, L (Complex.I • v) = Complex.I • L v) (v : B) :
    g t (L v) (L v) ≤ (∑ i, g t (L (e s i)) (L (e s i))) * g s v v := by
  let u := realFrame (e s)
  let w := L v
  have hd (a : S) (z : B) : 0 ≤ g a z z := diagonal_nonneg _ ((G).pos a) z
  by_cases hw : w = 0
  · change g t w w ≤ _
    rw [hw,map_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => hd _ _) (hd _ _)
  have he (i j) : g s (u i) (u j) = if i = j then 1 else 0 :=
    unitaryFrame_spec Ω hΩ s i j
  have hv := unitary_expansion (e s) (g s) he v
  have hs : ∑ i, g s v (u i) ^ 2 = g s v v := by
    simpa only [map_sum,map_smul,smul_eq_mul,← sq] using! congrArg (g s v) hv
  have hl : ∑ i, g s v (u i) * g t w (L (u i)) = g t w w := by
    simpa only [map_sum,map_smul,smul_eq_mul] using! congrArg
      (fun z => g t w (L z)) hv
  have hq : ∑ i, g t w (L (u i)) ^ 2 ≤
      g t w w * ∑ i, g t (L (e s i)) (L (e s i)) := by
    rw [Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i _ => by
      change g t w (L (e s i)) ^ 2 + g t w (L (Complex.I • e s i)) ^ 2 ≤ _
      rw [hL]
      exact projection Ω hΩ t w _
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => g s v (u i))
    (fun i => g t w (L (u i)))
  rw [hl,hs] at hc
  apply le_of_mul_le_mul_left _ ((G).pos t w hw)
  rw [← sq]
  exact (hc.trans (mul_le_mul_of_nonneg_left hq (hd s v))).trans_eq (by ring)

end NonlinearBKNMorphism.Vanishing
