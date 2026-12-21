import NonlinearBKNMorphism.Analysis.Integration.HorizontalTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Projecting the second slot of a balanced bivector

The column obtained by contracting the bivector against the differential
of any smooth function is divergence-free. In the product rule, one term
uses the balanced condition and the other pairs the bivector against a
symmetric Hessian. Applying this to each component of a local projection
gives the coefficients for integration of semibasic forms on the source.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Balanced

open MeasureTheory
open scoped Manifold ContDiff Topology

variable {E B X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : Measure X} {ν : Measure E} {n m : ℕ}
    {A : VolumeAtlas μ ν} (g : Balanced A n)

/-- Contract the second slot with the differential of a scalar function. -/
def gradientColumn (i : Fin A.count) (f : E → ℝ) (j : Fin A.dim) (y : E) : ℝ :=
  ∑ l, g.D i j l y * fderiv ℝ f y (A.basis l)

theorem gradientColumn_smooth (i : Fin A.count) (f : E → ℝ) (j : Fin A.dim) {y : E}
    (hy : y ∈ (A.patch i).chart.target) (hf : ContDiffAt ℝ 2 f y) :
    ContDiffAt ℝ 1 (g.gradientColumn i f j) y := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right le_rfl
  exact ContDiffAt.sum fun l _ =>
    (g.smooth i j l y hy).mul (hd.clm_apply contDiffAt_const)

theorem gradientColumn_closed (i : Fin A.count) (f : E → ℝ) {y : E}
    (hy : y ∈ (A.patch i).chart.target) (hf : ContDiffAt ℝ 2 f y) :
    ∑ j, fderiv ℝ (g.gradientColumn i f j) y (A.basis j) = 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right le_rfl
  have product (j : Fin A.dim) :
      fderiv ℝ (g.gradientColumn i f j) y (A.basis j) =
        ∑ l, (fderiv ℝ (g.D i j l) y (A.basis j) * fderiv ℝ f y (A.basis l) +
          g.D i j l y * fderiv ℝ (fderiv ℝ f) y (A.basis j) (A.basis l)) := by
    have hp (l : Fin A.dim) := ((g.smooth i j l y hy).differentiableAt one_ne_zero).hasFDerivAt.mul
      ((hd.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (A.basis l) y))
    have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hp l)
    refine (DFunLike.congr_fun hs.fderiv (A.basis j)).trans ?_
    simp [mul_comm, add_comm]
  simp_rw [product, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j l =>
    fderiv ℝ (g.D i j l) y (A.basis j) * fderiv ℝ f y (A.basis l))]
  simp only [← Finset.sum_mul, g.closed i _ _ hy, zero_mul, Finset.sum_const_zero, zero_add]
  have hx := (A.patch i).chart.map_target hy
  have he := g.inverse i _ hx (fderiv ℝ (fderiv ℝ f) y)
  rw [(A.patch i).chart.right_inv hy] at he
  apply (mul_eq_zero.mp (he.trans ?_)).resolve_left ((A.patch i).positive _ hx).ne'
  exact Finset.sum_eq_zero fun r _ =>
    sub_eq_zero.mpr (hf.isSymmSndFDerivAt (by simp) _ _)

variable [FiniteDimensional ℝ B]

/-- Partial contraction with the differential of a chart-dependent map. -/
theorem projected_inverse (b : Module.Basis (Fin m) ℝ B)
    (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (p : E → B) (hp : DifferentiableAt ℝ p ((A.patch i).chart x))
    (T : E →L[ℝ] B →L[ℝ] ℝ) :
    (A.patch i).jac x * (∑ j, ∑ k,
      g.gradientColumn i ((b.coord k).toContinuousLinearMap ∘ p) j ((A.patch i).chart x) *
        T (A.basis j) (b k)) =
    ∑ r, (T (g.v i x r) (fderiv ℝ p ((A.patch i).chart x) (g.w i x r)) -
      T (g.w i x r) (fderiv ℝ p ((A.patch i).chart x) (g.v i x r))) := by
  let y := (A.patch i).chart x
  let L := fderiv ℝ p y
  refine Eq.trans ?_ (g.inverse i x hx ((T.flip.comp L).flip))
  apply congrArg ((A.patch i).jac x * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gradientColumn, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h (k : Fin m) : fderiv ℝ ((b.coord k).toContinuousLinearMap ∘ p)
      ((A.patch i).chart x) (A.basis l) = b.coord k (L (A.basis l)) := by
    rw [((b.coord k).toContinuousLinearMap.hasFDerivAt.comp y hp.hasFDerivAt).fderiv]
    rfl
  simp_rw [h, mul_assoc, ← Finset.mul_sum]
  apply congrArg (g.D i j l y * ·)
  simpa only [map_sum, map_smul, smul_eq_mul] using!
    congrArg (T (A.basis j)) (b.sum_repr (L (A.basis l)))

/-- A balanced volume on the source gives a horizontal balance by
projecting the second argument. The projection may vary with the chart.
Only the source frame needs to be specified globally. -/
def projected (U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,E) x)
    (hv : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
      g.v i x r = A.coordVector (fun z => U z r) i x)
    (hw : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
      g.w i x r = A.coordVector (fun z => W z r) i x)
    (π : Fin A.count → E → B)
    (hπ : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 2 (π i) y) :
    HorizontalBalance A B (Module.finrank ℝ B) U W where
  b := Module.finBasis ℝ B
  D i j k := g.gradientColumn i (((Module.finBasis ℝ B).coord k).toContinuousLinearMap ∘ π i) j
  v i x r := fderiv ℝ (π i) ((A.patch i).chart x) (g.v i x r)
  w i x r := fderiv ℝ (π i) ((A.patch i).chart x) (g.w i x r)
  smooth i j k y hy := g.gradientColumn_smooth i _ j hy
    (((Module.finBasis ℝ B).coord k).toContinuousLinearMap.contDiff.contDiffAt.comp y (hπ i y hy))
  closed i k y hy := g.gradientColumn_closed i _ hy
    (((Module.finBasis ℝ B).coord k).toContinuousLinearMap.contDiff.contDiffAt.comp y (hπ i y hy))
  inverse i x hx T := by
    simp_rw [← hv i x hx, ← hw i x hx]
    exact g.projected_inverse (Module.finBasis ℝ B) i x hx (π i)
      ((hπ i _ ((A.patch i).chart.map_source hx)).differentiableAt (by decide)) T


section Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace S] [MeasurableSpace B] {σ : Measure S} {τ : Measure B}
    (U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,E) x)
    (hv : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
      g.v i x r = A.coordVector (fun z => U z r) i x)
    (hw : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
      g.w i x r = A.coordVector (fun z => W z r) i x)
    (A₀ : VolumeAtlas σ τ) (idx : Fin A.count → Fin A₀.count) (f : X → S)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f)
    (hm : ∀ i x, x ∈ (A.patch i).chart.source → f x ∈ (A₀.patch (idx i)).chart.source)
    (ha : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart.symm (A.patch i).chart.target)
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)

include hf hm ha hb in
omit [FiniteDimensional ℝ B] in
theorem projection_smooth (i : Fin A.count) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ 2 ((A₀.patch (idx i)).chart ∘ f ∘ (A.patch i).chart.symm) y := by
  have h := (hb (idx i)).comp (hf.comp_contMDiffOn (ha i))
    (fun z hz => hm i _ ((A.patch i).chart.map_target hz))
  exact ((contMDiffOn_iff_contDiffOn.mp h).contDiffAt
    ((A.patch i).chart.open_target.mem_nhds hy)).of_le (by simp)

/-- Use the source and target charts to project a balanced bivector
along a smooth map. No rank restriction on the map is necessary. -/
def along : HorizontalBalance A B (Module.finrank ℝ B) U W :=
  g.projected U W hv hw (fun i => (A₀.patch (idx i)).chart ∘ f ∘ (A.patch i).chart.symm)
    (projection_smooth A₀ idx f hf hm ha hb)

include hf hm ha hb in
omit [FiniteDimensional ℝ B] in
theorem projection_derivative (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (u : TangentSpace 𝓘(ℝ,E) x) :
    fderiv ℝ ((A₀.patch (idx i)).chart ∘ f ∘ (A.patch i).chart.symm) ((A.patch i).chart x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (A.patch i).chart x u) =
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (A₀.patch (idx i)).chart (f x)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x u) := by
  have he : ((A₀.patch (idx i)).chart ∘ f ∘ (A.patch i).chart.symm) ∘
      (A.patch i).chart =ᶠ[𝓝 x] (A₀.patch (idx i)).chart ∘ f := by
    filter_upwards [(A.patch i).chart.open_source.mem_nhds hx] with z hz
    simp only [Function.comp_apply, (A.patch i).chart.left_inv hz]
  have h := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,B))
  have hp := projection_smooth A₀ idx f hf hm ha hb i _ ((A.patch i).chart.map_source hx)
  rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr
    (hp.differentiableAt (by decide))) (A.chart_diff i x hx), mfderiv_eq_fderiv,
    mfderiv_comp x (A₀.chart_diff _ _ (hm i x hx)) (hf.mdifferentiable (by decide) x)] at h
  exact DFunLike.congr_fun h u

theorem along_v (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) (r : Fin n) :
    (g.along U W hv hw A₀ idx f hf hm ha hb).v i x r =
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (A₀.patch (idx i)).chart (f x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x (U x r)) := by
  dsimp only [along, projected]
  rw [hv i x hx r]
  exact projection_derivative A₀ idx f hf hm ha hb i x hx (U x r)

theorem along_w (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) (r : Fin n) :
    (g.along U W hv hw A₀ idx f hf hm ha hb).w i x r =
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (A₀.patch (idx i)).chart (f x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x (W x r)) := by
  dsimp only [along, projected]
  rw [hw i x hx r]
  exact projection_derivative A₀ idx f hf hm ha hb i x hx (W x r)

end Manifold
end NonlinearBKNMorphism.Bochner.Balanced
