import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

/-!
# Tensor products of Hermitian holomorphic lines

The frames of two atlases are multiplied on the intersections of the
neighbourhoods centred at the same point. The squared lengths multiply
there, so their logarithms add as germs in the preferred chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line.Atlas

open Filter Topology Subfibrations
open scoped Manifold ContDiff

variable {B M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace M] [ChartedSpace B M]
    (L N : Atlas B M)

/-- Tensor product with the product metric on the common refinement. -/
def tensor : Atlas B M where
  U i := L.U i ∩ N.U i
  opened i := (L.opened i).inter (N.opened i)
  center i := ⟨L.center i, N.center i⟩
  g i j := L.g i j * N.g i j
  reg i j s hi hj := (L.reg i j s hi.1 hj.1).mul (N.reg i j s hi.2 hj.2)
  diag i s hi := by rw [Pi.mul_apply, L.diag _ _ hi.1, N.diag _ _ hi.2, mul_one]
  cocycle i j k s hi hj hk := by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, L.cocycle _ _ _ _ hi.1 hj.1 hk.1, N.cocycle _ _ _ _ hi.2 hj.2 hk.2]
  h i := L.h i * N.h i
  pos i s hi := mul_pos (L.pos _ _ hi.1) (N.pos _ _ hi.2)
  smooth i s hi := (L.smooth i s hi.1).mul (N.smooth i s hi.2)
  metric i j s hi hj := by
    simp only [Pi.mul_apply, L.metric i j s hi.1 hj.1, N.metric i j s hi.2 hj.2, norm_mul, mul_pow]
    ring

theorem tensor_U (i : M) : (L.tensor N).U i = L.U i ∩ N.U i := rfl

theorem tensor_g (i j : M) : (L.tensor N).g i j = L.g i j * N.g i j := rfl

theorem tensor_h (i : M) : (L.tensor N).h i = L.h i * N.h i := rfl

open private dc dcL dc_smooth from NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

private theorem levi_add {f g : B → ℝ} {x : B}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    levi (f + g) x = levi f x + levi g x := by
  have h : dc (f + g) =ᶠ[𝓝 x] dc f + dc g := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hg.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hz
    have he := ((hy.differentiableAt one_ne_zero).hasFDerivAt.add
      (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    unfold dc
    rw [he, map_add]
    rfl
  rw [levi, h.extDeriv_eq, extDeriv_add ((dc_smooth hf).differentiableAt (by simp))
    ((dc_smooth hg).differentiableAt (by simp))]
  rfl

theorem tensor_weightChart (s : M) :
    (L.tensor N).weightChart s s =ᶠ[𝓝 (chartAt B s s)]
      (L.weightChart s s + N.weightChart s s) := by
  have hs := mem_chart_source B s
  have h := (chartAt B s).symm.continuousAt ((chartAt B s).map_source hs)
  have hu : (chartAt B s).symm (chartAt B s s) ∈ (L.tensor N).U s := by
    rw [(chartAt B s).left_inv hs]
    exact (L.tensor N).center s
  filter_upwards [h.eventually (((L.tensor N).opened s).eventually_mem hu)] with y hy
  exact Real.log_mul (L.pos s _ hy.1).ne' (N.pos s _ hy.2).ne'

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 M]

/-- Additivity holds for the actual forms with the induced metric. -/
theorem c₁_tensor : (L.tensor N).c₁ = L.c₁ + N.c₁ := by
  funext s
  have hs := mem_chart_source B s
  have hu : (chartAt B s).symm (chartAt B s s) ∈ (L.tensor N).U s := by
    rw [(chartAt B s).left_inv hs]
    exact (L.tensor N).center s
  have ht := (chartAt B s).map_source hs
  simp only [c₁, Pi.add_apply, levi_congr (L.tensor_weightChart N s),
    levi_add (L.chart_log s ht hu.1) (N.chart_log s ht hu.2), smul_add]
  rfl

end NonlinearBKNMorphism.Bochner.Line.Atlas
