import NonlinearBKNMorphism.Analysis.Integration.Vanishing
import NonlinearBKNMorphism.Analysis.Integration.Balanced

/-!
# The horizontal trace on the total space

A semibasic one-form can be integrated by parts on the total space.
Only the columns dual to base covectors enter the calculation. These
columns include both the base density and the relative volume density.
The frame and its lifts are used pointwise and need no regularity.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory Filter
open scoped Manifold Topology

variable {E B X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : Measure X} {ν : Measure E} {n m : ℕ}
    {A : VolumeAtlas μ ν}
    {U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,E) x}

/-- A lifted inverse bivector. Unlike the balanced volume atlas on the
base, this requires no condition on columns dual to vertical covectors. -/
structure HorizontalBalance (A : VolumeAtlas μ ν) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] (m : ℕ) (U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,E) x) where
  b : Module.Basis (Fin m) ℝ B
  D : Fin A.count → Fin A.dim → Fin m → E → ℝ
  v : Fin A.count → X → Fin n → B
  w : Fin A.count → X → Fin n → B
  smooth : ∀ i j l y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (D i j l) y
  closed : ∀ i l y, y ∈ (A.patch i).chart.target →
    ∑ j, fderiv ℝ (D i j l) y (A.basis j) = 0
  inverse : ∀ i x, x ∈ (A.patch i).chart.source → ∀ T : E →L[ℝ] B →L[ℝ] ℝ,
    (A.patch i).jac x * (∑ j, ∑ l, D i j l ((A.patch i).chart x) * T (A.basis j) (b l)) =
      ∑ r, (T (A.coordVector (fun y => U y r) i x) (w i x r) -
             T (A.coordVector (fun y => W y r) i x) (v i x r))

namespace HorizontalBalance

variable (g : HorizontalBalance A B m U W)

/-- A one-form in base coordinates depending on the total-space point.
Overlap is tested on values alone, on a spanning family. -/
structure Form where
  α : Fin A.count → E → B →L[ℝ] ℝ
  smooth : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (α i) y
  p : X → Fin n → ℝ
  q : X → Fin n → ℝ
  first : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
    α i ((A.patch i).chart x) (g.v i x r) = p x r
  second : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
    α i ((A.patch i).chart x) (g.w i x r) = q x r

namespace Form
variable {g} (a : g.Form)

def field (x : X) : TangentSpace 𝓘(ℝ,E) x :=
  ∑ r, (a.q x r • U x r - a.p x r • W x r)

def trace (i : Fin A.count) (x : X) : ℝ :=
  ∑ r, (fderiv ℝ (a.α i) ((A.patch i).chart x)
    (A.coordVector (fun y => U y r) i x) (g.w i x r) -
    fderiv ℝ (a.α i) ((A.patch i).chart x)
    (A.coordVector (fun y => W y r) i x) (g.v i x r))

theorem dual [FiniteDimensional ℝ E] (i : Fin A.count) (j : Fin A.dim)
    (y : E) (hy : y ∈ (A.patch i).chart.target) :
    A.weighted a.field i j y = ∑ l, g.D i j l y * a.α i y (g.b l) := by
  let x := (A.patch i).chart.symm y
  have hx : x ∈ (A.patch i).chart.source := (A.patch i).chart.map_target hy
  have he : (A.patch i).chart x = y := (A.patch i).chart.right_inv hy
  let c := (A.basis.coord j).toContinuousLinearMap
  have h := g.inverse i x hx (c.smulRight (a.α i y))
  rw [he] at h
  have cb (k : Fin A.dim) : c (A.basis k) = if k = j then 1 else 0 := by
    simp [c, Module.Basis.coord_apply, Finsupp.single_apply]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    cb, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have hq (r) : a.α i y (g.w i x r) = a.q x r := by rw [← he]; exact a.second i x hx r
  have hp (r) : a.α i y (g.v i x r) = a.p x r := by rw [← he]; exact a.first i x hx r
  simp only [hq, hp] at h
  rw [← he, ← mul_right_inj' ((A.patch i).positive x hx).ne', A.evaluated _ _ _ _ hx, he, h]
  change c (A.coordVector a.field i x) = _
  simp only [VolumeAtlas.coordVector, field, map_sum, map_sub, map_smul, smul_eq_mul, mul_comm]

variable [FiniteDimensional ℝ E]

private theorem germ (i : Fin A.count) (j : Fin A.dim) {y : E}
    (hy : y ∈ (A.patch i).chart.target) :
    A.weighted a.field i j =ᶠ[𝓝 y] (fun t => ∑ l, g.D i j l t * a.α i t (g.b l)) :=
  Filter.eventually_of_mem ((A.patch i).chart.open_target.mem_nhds hy) fun t ht => a.dual i j t ht

theorem regular (i : Fin A.count) (j : Fin A.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) : ContDiffAt ℝ 1 (A.weighted a.field i j) y := by
  apply ContDiffAt.congr_of_eventuallyEq _ (a.germ i j hy)
  exact ContDiffAt.sum fun l _ =>
    (g.smooth i j l y hy).mul ((a.smooth i y hy).clm_apply contDiffAt_const)

theorem local_product (i : Fin A.count) (j : Fin A.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) :
    fderiv ℝ (A.weighted a.field i j) y (A.basis j) =
    ∑ l, (fderiv ℝ (g.D i j l) y (A.basis j) * a.α i y (g.b l) +
      g.D i j l y * fderiv ℝ (a.α i) y (A.basis j) (g.b l)) := by
  have hp (l : Fin m) := ((g.smooth i j l y hy).differentiableAt one_ne_zero).hasFDerivAt.mul
    (((a.smooth i y hy).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (g.b l) y))
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hp l)
  rw [(hs.congr_of_eventuallyEq (a.germ i j hy)).fderiv]
  simp [mul_comm, add_comm]

theorem div_eq (i : Fin A.count) (s : X) (hs : s ∈ (A.patch i).chart.source) :
    A.divIn a.field i s = a.trace i s := by
  have hy := (A.patch i).chart.map_source hs
  unfold VolumeAtlas.divIn trace
  rw [← g.inverse i s hs ((fderiv ℝ (a.α i) ((A.patch i).chart s)))]
  congr 1
  simp_rw [a.local_product i _ _ hy, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j l => fderiv ℝ (g.D i j l) ((A.patch i).chart s)
    (A.basis j) * a.α i ((A.patch i).chart s) (g.b l))]
  simp only [← Finset.sum_mul, g.closed i _ _ hy, zero_mul, Finset.sum_const_zero, zero_add]

/-- On a compactly covered space a horizontal trace with one sign
vanishes pointwise. No choice of measure on each individual fiber is needed. -/
theorem vanish [BorelSpace E] [Measure.IsAddHaarMeasure ν] [OpensMeasurableSpace X]
    (ρ : X → ℝ) (h : ∀ i x, x ∈ (A.patch i).chart.source → ρ x = a.trace i x)
    (hn : ∀ x, ρ x ≤ 0) : ∀ x, ρ x = 0 := by
  have hd : A.HasDivergence a.field ρ :=
    ⟨a.regular, fun i x hx => (h i x hx).trans (a.div_eq i x hx).symm⟩
  exact hd.vanish hn

end Form
end HorizontalBalance
end NonlinearBKNMorphism.Bochner
