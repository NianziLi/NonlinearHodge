import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerMetricLeviCivita
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Change of coordinates for the fiber Levi-Civita derivative -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.KahlerParallel

open RelativeSymplectic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

set_option maxSynthPendingDepth 4 in
omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem metric_pullback_derivative {g : V → Form V} {k : W → Form W}
    {F : V → W} {p : V}
    (hg : DifferentiableAt ℝ g p) (hk : DifferentiableAt ℝ k (F p))
    (hd : DifferentiableAt ℝ F p) (hA : DifferentiableAt ℝ (fderiv ℝ F) p)
    (metric : ∀ᶠ q in 𝓝 p, ∀ u v, g q u v = k (F q) (fderiv ℝ F q u) (fderiv ℝ F q v))
    (a u v : V) :
    fderiv ℝ g p a u v =
      fderiv ℝ k (F p) (fderiv ℝ F p a) (fderiv ℝ F p u) (fderiv ℝ F p v) +
      k (F p) (fderiv ℝ (fderiv ℝ F) p a u) (fderiv ℝ F p v) +
      k (F p) (fderiv ℝ F p u) (fderiv ℝ (fderiv ℝ F) p a v) := by
  let A := fderiv ℝ F
  have dk : HasFDerivAt k (fderiv ℝ k (F p)) (F p) :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := k) (x := F p) hk
  have dkF : HasFDerivAt (fun q => k (F q)) ((fderiv ℝ k (F p)).comp (A p)) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := F) (g := k) p dk hd.hasFDerivAt
  have dA (w : V) := hA.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have eq : (fun q => g q u v) =ᶠ[𝓝 p] fun q => k (F q) (A q u) (A q v) :=
    metric.mono (fun q h => h u v)
  have ev := ((dkF.clm_apply (dA u)).clm_apply (dA v)).fderiv
  rw [← fderiv_metric_eval hg, eq.fderiv_eq, ev]
  simp [A]
  ring

set_option maxSynthPendingDepth 4 in
omit [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W] in
/-- The torsion-free metric connections in two coordinate systems are
related by the derivative and Hessian of the coordinate change. The
metric is compared on a neighborhood, so its actual derivative enters. -/
theorem christoffel_change_coordinates {g : V → Form V} {k : W → Form W}
    {F : V → W} {p : V} (G : KahlerMetricAt g p) (K : KahlerMetricAt k (F p))
    (hkSymm : ∀ u v, k (F p) u v = k (F p) v u)
    (hg : DifferentiableAt ℝ g p) (hk : DifferentiableAt ℝ k (F p))
    (hF : ContDiffAt ℝ 2 F p) (onto : Function.Surjective (fderiv ℝ F p))
    (metric : ∀ᶠ q in 𝓝 p, ∀ u v, g q u v = k (F q) (fderiv ℝ F q u) (fderiv ℝ F q v))
    (a u : V) :
    fderiv ℝ F p (G.christoffel a u) =
      K.christoffel (fderiv ℝ F p a) (fderiv ℝ F p u) + fderiv ℝ (fderiv ℝ F) p a u := by
  let A := fderiv ℝ F p
  let S := fderiv ℝ (fderiv ℝ F) p
  have hA : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have symmS : IsSymmSndFDerivAt ℝ F p := hF.isSymmSndFDerivAt (by simp)
  let D := fun a u => A (G.christoffel a u) - (K.christoffel (A a) (A u) + S a u)
  have Dsymm (a u : V) : D a u = D u a := by
    dsimp only [D]
    rw [G.torsionFree a u, K.torsionFree (A a) (A u), symmS a u]
  have Dskew (a u v : V) : k (F p) (D a u) (A v) + k (F p) (A u) (D a v) = 0 := by
    have h := metric_pullback_derivative hg hk (hF.differentiableAt (by norm_num)) hA metric a u v
    change fderiv ℝ g p a u v = fderiv ℝ k (F p) (A a) (A u) (A v) +
      k (F p) (S a u) (A v) + k (F p) (A u) (S a v) at h
    rw [G.metricCompatible, K.metricCompatible, metric.self_of_nhds, metric.self_of_nhds] at h
    dsimp only [D]
    simp only [map_sub, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
    linarith
  have zero (a u v : V) : k (F p) (D a u) (A v) = 0 := by
    have e₁ := Dskew a u v
    have e₂ := Dskew u v a
    have e₃ := Dskew v a u
    rw [hkSymm (A u), Dsymm a v] at e₁
    rw [hkSymm (A v), Dsymm u a] at e₂
    rw [hkSymm (A a), Dsymm v u] at e₃
    linarith
  apply sub_eq_zero.mp
  change D a u = 0
  by_contra ne
  obtain ⟨v,hv⟩ := onto (D a u)
  have e := zero a u v
  rw [hv] at e
  exact (ne_of_gt (K.positive _ ne)) e

set_option maxSynthPendingDepth 4 in
omit [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W] in
/-- The covariant derivative of a pushed-forward field transforms
tensorially on a fiber overlap. -/
theorem covariantDerivative_change_coordinates {g : V → Form V} {k : W → Form W}
    {F : V → W} {p : V} (G : KahlerMetricAt g p) (K : KahlerMetricAt k (F p))
    (hkSymm : ∀ u v, k (F p) u v = k (F p) v u)
    (hg : DifferentiableAt ℝ g p) (hk : DifferentiableAt ℝ k (F p))
    (hF : ContDiffAt ℝ 2 F p) (onto : Function.Surjective (fderiv ℝ F p))
    (metric : ∀ᶠ q in 𝓝 p, ∀ u v, g q u v = k (F q) (fderiv ℝ F q u) (fderiv ℝ F q v))
    {X : V → V} {Y : W → W} (hX : DifferentiableAt ℝ X p)
    (hY : DifferentiableAt ℝ Y (F p))
    (field : ∀ᶠ q in 𝓝 p, Y (F q) = fderiv ℝ F q (X q)) (a : V) :
    covariantDerivative K Y (fderiv ℝ F p a) = fderiv ℝ F p (covariantDerivative G X a) := by
  let A := fderiv ℝ F
  have hA : DifferentiableAt ℝ A p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dY : HasFDerivAt (fun q => Y (F q)) ((fderiv ℝ Y (F p)).comp (A p)) p :=
    hY.hasFDerivAt.comp p (hF.differentiableAt (by norm_num)).hasFDerivAt
  have dAX := (hA.hasFDerivAt.clm_apply hX.hasFDerivAt).fderiv
  have eq : (fun q => Y (F q)) =ᶠ[𝓝 p] fun q => A q (X q) := field
  have chain : fderiv ℝ Y (F p) (A p a) = A p (fderiv ℝ X p a) + fderiv ℝ A p a (X p) :=
    congrArg (fun P : V →L[ℝ] W => P a) ((dY.fderiv.symm.trans eq.fderiv_eq).trans dAX)
  simp only [covariantDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    field.self_of_nhds, map_add]
  rw [chain, christoffel_change_coordinates G K hkSymm hg hk hF onto metric]
  abel

set_option maxSynthPendingDepth 4 in
omit [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W] in
/-- Parallelism is independent of the chosen fiber coordinates. -/
theorem parallel_iff_of_coordinate_change {g : V → Form V} {k : W → Form W}
    {F : V → W} {p : V} {q : W} (Fq : F p = q)
    (G : KahlerMetricAt g p) (K : KahlerMetricAt k q)
    (hkSymm : ∀ u v, k q u v = k q v u)
    (hg : DifferentiableAt ℝ g p) (hk : DifferentiableAt ℝ k q)
    (hF : ContDiffAt ℝ 2 F p) (bijective : Function.Bijective (fderiv ℝ F p))
    (metric : ∀ᶠ q in 𝓝 p, ∀ u v, g q u v = k (F q) (fderiv ℝ F q u) (fderiv ℝ F q v))
    {X : V → V} {Y : W → W} (hX : DifferentiableAt ℝ X p)
    (hY : DifferentiableAt ℝ Y q)
    (field : ∀ᶠ q in 𝓝 p, Y (F q) = fderiv ℝ F q (X q)) :
    covariantDerivative G X = 0 ↔ covariantDerivative K Y = 0 := by
  subst q
  have changeCov := covariantDerivative_change_coordinates G K hkSymm hg hk hF
    bijective.2 metric hX hY field
  constructor
  · intro h
    ext w
    obtain ⟨v,rfl⟩ := bijective.2 w
    simpa only [h, ContinuousLinearMap.zero_apply, map_zero] using changeCov v
  · intro h
    ext v
    apply bijective.1
    simpa only [h, ContinuousLinearMap.zero_apply, map_zero] using (changeCov v).symm

end NonlinearHodge.PaperGeometry.KahlerParallel
