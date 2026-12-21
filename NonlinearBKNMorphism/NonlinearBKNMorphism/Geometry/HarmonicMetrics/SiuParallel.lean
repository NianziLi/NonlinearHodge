import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedMetricAndVolume

/-!
The Levi-Civita symbols of the Kähler source metric in the harmonic
map equation preserve multiplication by i. The coordinate calculation
uses the closedness equation for the actual chart expression of ω.
-/

noncomputable section
open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD twoChart closedAt)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem component_deriv {g : E → Bil E} {z : E}
    (hg : DifferentiableAt ℝ g z) (u v w : E) :
    fderiv ℝ (fun y => g y v w) z u = fderiv ℝ g z u v w := by
  let ev : Bil E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp z hg.hasFDerivAt).fderiv u

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

omit [IsScalarTower ℝ ℂ E] in
private theorem parallel_of_closed {g W : E → Bil E} {z : E}
    (hg : DifferentiableAt ℝ g z) (hi : (g z).IsInvertible)
    (hs : ∀ y u v, g y u v = g y v u)
    (hh : ∀ᶠ y in 𝓝 z, ∀ u v, g y (Complex.I • u) (Complex.I • v) = g y u v)
    (hW : DifferentiableAt ℝ W z) (hc : closedAt W z)
    (he : ∀ᶠ y in 𝓝 z, ∀ u v, W y u v = g y (Complex.I • u) v)
    (a u : E) :
    metricChristoffel g z a (Complex.I • u) = Complex.I • metricChristoffel g z a u := by
  let T := fderiv ℝ g z
  have ds (a u v : E) : T a u v = T a v u := by
    have e : (fun y => g y u v) = fun y => g y v u := funext fun y => hs y u v
    rw [← component_deriv hg, ← component_deriv hg, e]
  have dh (a u v : E) : T a (Complex.I • u) (Complex.I • v) = T a u v := by
    have e : (fun y => g y (Complex.I • u) (Complex.I • v)) =ᶠ[𝓝 z] fun y => g y u v :=
      hh.mono fun _ h => h u v
    rw [← component_deriv hg, ← component_deriv hg, e.fderiv_eq]
  have skew (u v : E) : g z (Complex.I • u) v = -g z u (Complex.I • v) := by
    have h := hh.self_of_nhds u (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have dk (a u v : E) : T a (Complex.I • u) v = -T a u (Complex.I • v) := by
    have h := dh a u (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have dw (a u v : E) : fderiv ℝ W z a u v = T a (Complex.I • u) v := by
    have e : (fun y => W y u v) =ᶠ[𝓝 z] fun y => g y (Complex.I • u) v :=
      he.mono fun _ h => h u v
    rw [← component_deriv hW, ← component_deriv hg, e.fderiv_eq]
  have cyclic (a u v : E) :
      T a (Complex.I • u) v + T u (Complex.I • v) a + T v (Complex.I • a) u = 0 := by
    have h := hc a u v
    rw [dw,dw,dw,dk u a v,ds u a (Complex.I • v)] at h
    linarith only [h]
  have pair := isMetricChristoffelAt_metricChristoffel hi
  apply hi.injective
  apply ContinuousLinearMap.ext
  intro v
  rw [skew, pair, pair]
  have c₁ := cyclic a u v
  have c₂ := cyclic a (Complex.I • u) (Complex.I • v)
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
    neg_apply, dh] at c₂
  rw [dk a u v,dk v a u,ds u (Complex.I • v) a] at c₁
  rw [ds (Complex.I • u) v a] at c₂
  rw [dk a u v]
  linarith only [c₁,c₂]

end Local

attribute [local instance] Submersion.underlyingRealManifold

universe u
variable {S : ComplexManifold.{u}} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

/-- Hermitian symmetry and parallelism of the original complex structure
for the actual Levi-Civita coefficients of the Kähler source. -/
theorem kahler_parallel {om : S.carrier → Bil S.model} (hom : IsKahler om)
    (x : S.carrier) (z : S.model) (hz : z ∈ (chartAt S.model x).target) :
    let G := metricInChart (LiftedSource.metric (S := S) id om) x
    (∀ u v, G z (Complex.I • u) (Complex.I • v) = G z u v) ∧
    ∀ u v, metricChristoffel G z u (Complex.I • v) =
      Complex.I • metricChristoffel G z u v := by
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  intro G
  let c := chartAt S.model x
  let W := twoChart om x
  have hg := LiftedSource.base_smooth (S := S) hom
  have hd : ContDiffAt ℝ ∞ G z := by
    have h := metricInChart_smooth hg x (c.symm z) (c.map_target hz)
    rw [c.right_inv hz] at h
    exact h
  have hi : (G z).IsInvertible := by
    have h := metricInChart_isInvertible _ hg.2.1 (c.map_target hz)
    rw [c.right_inv hz] at h
    exact h
  have hs (y u v : S.model) : G y u v = G y v u := hg.1 _ _ _
  have eval (y : S.model) (hy : y ∈ c.target) (u v : S.model) :
      G y u v = W y u (Complex.I • v) := by
    unfold G
    rw [LiftedSource.metricInChart_eq _ _ hy]
    change om (c.symm y) (chartD x y u) (Complex.I • chartD x y v) =
      om (c.symm y) (chartD x y u) (chartD x y (Complex.I • v))
    rw [LiftedSource.chartD_complex (S := S) x hy]
  have inv (y : S.model) (hy : y ∈ c.target) (u v : S.model) :
      W y (Complex.I • u) (Complex.I • v) = W y u v := by
    change om (c.symm y) (chartD x y (Complex.I • u)) (chartD x y (Complex.I • v)) =
      om (c.symm y) (chartD x y u) (chartD x y v)
    rw [LiftedSource.chartD_complex (S := S) x hy,
      LiftedSource.chartD_complex (S := S) x hy,hom.2.1]
  have hh : ∀ᶠ y in 𝓝 z, ∀ u v, G y (Complex.I • u) (Complex.I • v) = G y u v := by
    filter_upwards [c.open_target.mem_nhds hz] with y hy u v
    rw [eval y hy,eval y hy,inv y hy]
  have he : ∀ᶠ y in 𝓝 z, ∀ u v, W y u v = G y (Complex.I • u) v := by
    filter_upwards [c.open_target.mem_nhds hz] with y hy u v
    rw [eval y hy,inv y hy]
  obtain ⟨hw,hc⟩ := hom.1.2 x z hz
  exact ⟨hh.self_of_nhds, parallel_of_closed (hd.differentiableAt (by simp)) hi hs hh
    (hw.differentiableAt (by simp)) hc he⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
