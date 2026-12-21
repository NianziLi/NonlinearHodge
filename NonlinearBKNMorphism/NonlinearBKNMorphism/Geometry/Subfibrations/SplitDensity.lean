import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts
import NonlinearBKNMorphism.Geometry.Correspondence.GraphDensity

/-!
# Product densities of a split Hermitian metric

In an arbitrary real submersion chart the horizontal lift need not
agree with coordinate translation. A triangular shear of determinant
one removes this difference. The two Gram determinants then multiply,
with the factorial normalization of the top exterior powers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory
open scoped Manifold ContDiff

namespace SplitDensity

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

def shear (L : B →ₗ[ℝ] V) : B × V →ₗ[ℝ] B × V :=
  (LinearMap.fst ℝ B V).prod ((LinearMap.snd ℝ B V) - L.comp (LinearMap.fst ℝ B V))

theorem shear_det (L : B →ₗ[ℝ] V) : (shear L).det = 1 := by
  let M := (shear L).toContinuousLinearMap
  have h := Graphs.GraphVolume.block_det M (ContinuousLinearMap.id ℝ B) (fun _ => rfl)
  have e : Graphs.GraphVolume.fiberBlock M = LinearMap.id := by
    ext v
    change (shear L (0,v)).2 = v
    change v - L 0 = v
    rw [map_zero,sub_zero]
  change M.det = _
  rw [h,e,LinearMap.det_id,mul_one]
  exact LinearMap.det_id

variable {n k : ℕ} (b : Module.Basis (Fin (2*n)) ℝ B) (e : Module.Basis (Fin (2*k)) ℝ V)

def orthogonal (l : ℝ) (a : LinearMap.BilinForm ℝ B) (d : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm ℝ (B × V) :=
  l • a.comp (LinearMap.fst ℝ B V) (LinearMap.fst ℝ B V) +
    d.comp (LinearMap.snd ℝ B V) (LinearMap.snd ℝ B V)

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem orthogonal_det (l : ℝ) (a : LinearMap.BilinForm ℝ B) (d : LinearMap.BilinForm ℝ V) :
    (LinearMap.BilinForm.toMatrix (b.prod e) (orthogonal l a d)).det =
      l ^ (2*n) * (LinearMap.BilinForm.toMatrix b a).det * (LinearMap.BilinForm.toMatrix e d).det := by
  have h : LinearMap.BilinForm.toMatrix (b.prod e) (orthogonal l a d) =
      Matrix.fromBlocks (l • LinearMap.BilinForm.toMatrix b a) 0
        0 (LinearMap.BilinForm.toMatrix e d) := by
    ext (i|i) (j|j) <;>
      simp [LinearMap.BilinForm.toMatrix_apply, orthogonal, Module.Basis.prod_apply]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin]

theorem gram_det (l : ℝ) (a : LinearMap.BilinForm ℝ B) (d : LinearMap.BilinForm ℝ V)
    (g : LinearMap.BilinForm ℝ (B × V)) (L : B →ₗ[ℝ] V)
    (h : ∀ u v : B × V, g u v = l * a u.1 v.1 + d (u.2 - L u.1) (v.2 - L v.1)) :
    (LinearMap.BilinForm.toMatrix (b.prod e) g).det =
      l ^ (2*n) * (LinearMap.BilinForm.toMatrix b a).det * (LinearMap.BilinForm.toMatrix e d).det := by
  have hg : g = (orthogonal l a d).comp (shear L) (shear L) :=
    LinearMap.BilinForm.ext fun u v => h u v
  rw [hg, LinearMap.BilinForm.toMatrix_comp (b.prod e), Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, shear_det, one_mul, mul_one, orthogonal_det]

variable {X S Y : Type*}
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]

/-- The volume attached to the top exterior power in a submersion
chart is the product of the two top-power densities, multiplied by
the binomial coefficient and the nth power of the horizontal scale. -/
theorem chartDensity (g : MetricTensor (B × V) X) (a : MetricTensor B S)
    (d : MetricTensor V Y) (c : OpenPartialHomeomorph X (B × V))
    (q : OpenPartialHomeomorph S B) (r : OpenPartialHomeomorph Y V)
    (x : X) (s : S) (y : Y) {l : ℝ} (hl : 0 < l) (L : B →ₗ[ℝ] V)
    (h : ∀ u v : B × V, g.chartGram c x u v =
      l * a.chartGram q s u.1 v.1 + d.chartGram r y (u.2 - L u.1) (v.2 - L v.1)) :
    g.chartDensity (b.prod e) (n+k) c x =
      ((n+k).choose k : ℝ) * l ^ n * a.chartDensity b n q s * d.chartDensity e k r y := by
  unfold MetricTensor.chartDensity
  rw [gram_det b e l _ _ _ L h,abs_mul,abs_mul,abs_of_pos (pow_pos hl _),
    Real.sqrt_mul (mul_nonneg (pow_nonneg hl.le _) (abs_nonneg _)),
    Real.sqrt_mul (pow_nonneg hl.le _),show l ^ (2*n) = (l ^ n)^2 by rw [mul_comm,pow_mul],
    Real.sqrt_sq (pow_nonneg hl.le _),
    ← Nat.add_choose_mul_factorial_mul_factorial n k]
  push_cast
  ring

open Coupling.Global

variable {f : X → S} {i : Y → X} {s : S} (c : OpenPartialHomeomorph X (B × V))
    (q : OpenPartialHomeomorph S B) (r : OpenPartialHomeomorph Y V)

local notation "E" => B × V

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y] in
/-- In a projecting chart, subtracting the lift of the horizontal
component and taking the fiber velocity differ by a shear. -/
theorem decomposition
    (x : X) (y : Y) (hc : x ∈ c.source)
    (cf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source)
    (cb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target)
    (H : B →ₗ[ℝ] E) (right : ∀ a, D E B f x (H a) = a)
    (forward : ∀ v, (D E E c x v).1 = D B B q s (D E B f x v))
    (back : ∀ a, D B B q s (MetricTensor.chartInverse q s a) = a)
    (vertical : ∀ z, D E E c x (D V E i y (MetricTensor.chartInverse r y z)) = (0,z)) :
    ∃ L : B →ₗ[ℝ] V, ∀ u : E, MetricTensor.chartInverse c x u =
      H (MetricTensor.chartInverse q s u.1) +
        D V E i y (MetricTensor.chartInverse r y (u.2 - L u.1)) := by
  let L := (LinearMap.snd ℝ B V).comp ((D E E c x).toLinearMap.comp
    (H.comp (MetricTensor.chartInverse q s).toLinearMap))
  refine ⟨L,fun u => ?_⟩
  have h (v : E) : MetricTensor.chartInverse c x (D E E c x v) = v :=
    MetricTensor.chartInverse_forward c cf cb x hc v
  apply Function.LeftInverse.injective h
  rw [map_add,vertical]
  have e' : D E E c x (MetricTensor.chartInverse c x u) = u :=
    MetricTensor.forward_chartInverse c cf cb x hc u
  rw [e']
  apply Prod.ext
  · rw [Prod.fst_add,forward,right,back,add_zero]
  · change u.2 = L u.1 + (u.2 - L u.1)
    abel

end SplitDensity
end NonlinearBKNMorphism.Bochner

