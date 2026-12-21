import NonlinearBKNMorphism.Analysis.Integration.Divergence

/-!
# The balanced integration step

In real coordinates the inverse Hermitian bivector multiplied by the
volume density has divergence-free columns precisely in the balanced
case. Contract it with a one-form. We compute the divergence of this
vector field and integrate by parts using the volume atlas. Neither
an integral identity nor a decomposition of the target density occurs
in the geometric data.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory
open scoped Manifold Topology

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace E S]
    {μ : Measure S} {ν : Measure E} {n : ℕ}

/-- A volume atlas with the density-weighted inverse form. The frame is
given at each point of the chart. Zero directions may pad a frame, for
example in a calculation with a submersion-adapted basis. -/
structure Balanced (A : VolumeAtlas μ ν) (n : ℕ) where
  D : Fin A.count → Fin A.dim → Fin A.dim → E → ℝ
  v : Fin A.count → S → Fin n → E
  w : Fin A.count → S → Fin n → E
  smooth : ∀ i j l y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (D i j l) y
  closed : ∀ i l y, y ∈ (A.patch i).chart.target →
    ∑ j, fderiv ℝ (D i j l) y (A.basis j) = 0
  inverse : ∀ i s, s ∈ (A.patch i).chart.source → ∀ B : E →L[ℝ] E →L[ℝ] ℝ,
    (A.patch i).jac s * (∑ j, ∑ l, D i j l ((A.patch i).chart s) * B (A.basis j) (A.basis l)) =
      ∑ r, (B (v i s r) (w i s r) - B (w i s r) (v i s r))

variable {A : VolumeAtlas μ ν} (g : Balanced A n)

/-- The local coefficients of a one-form and the global vector field
obtained by contracting with the inverse form. The agreement is order
zero. The equation on derivatives is proved below. -/
structure Primitive where
  α : Fin A.count → E → E →L[ℝ] ℝ
  smooth : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (α i) y
  V : (s : S) → TangentSpace 𝓘(ℝ, E) s
  dual : ∀ i j y, y ∈ (A.patch i).chart.target →
    A.weighted V i j y = ∑ l, g.D i j l y * α i y (A.basis l)

namespace Primitive
variable {g} (a : Primitive g)

def coeffD (i : Fin A.count) (s : S) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (a.α i) ((A.patch i).chart s)

def trace (i : Fin A.count) (s : S) : ℝ :=
  ∑ r, (a.coeffD i s (g.v i s r) (g.w i s r) - a.coeffD i s (g.w i s r) (g.v i s r))

private theorem germ (i : Fin A.count) (j : Fin A.dim) {y : E}
    (hy : y ∈ (A.patch i).chart.target) :
    A.weighted a.V i j =ᶠ[𝓝 y] (fun t => ∑ l, g.D i j l t * a.α i t (A.basis l)) :=
  Filter.eventually_of_mem ((A.patch i).chart.open_target.mem_nhds hy) fun t ht => a.dual i j t ht

theorem regular (i : Fin A.count) (j : Fin A.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) : ContDiffAt ℝ 1 (A.weighted a.V i j) y := by
  apply ContDiffAt.congr_of_eventuallyEq _ (a.germ i j hy)
  exact ContDiffAt.sum fun l _ =>
    (g.smooth i j l y hy).mul ((a.smooth i y hy).clm_apply contDiffAt_const)

theorem local_product (i : Fin A.count) (j : Fin A.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) :
    fderiv ℝ (A.weighted a.V i j) y (A.basis j) =
    ∑ l, (fderiv ℝ (g.D i j l) y (A.basis j) * a.α i y (A.basis l) +
      g.D i j l y * fderiv ℝ (a.α i) y (A.basis j) (A.basis l)) := by
  have hp (l : Fin A.dim) := ((g.smooth i j l y hy).differentiableAt one_ne_zero).hasFDerivAt.mul
    (((a.smooth i y hy).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (A.basis l) y))
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hp l)
  rw [(hs.congr_of_eventuallyEq (a.germ i j hy)).fderiv]
  simp [mul_comm, add_comm]

theorem div_eq (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    A.divIn a.V i s = a.trace i s := by
  have hy := (A.patch i).chart.map_source hs
  unfold VolumeAtlas.divIn trace
  rw [← g.inverse i s hs (a.coeffD i s)]
  congr 1
  simp_rw [a.local_product i _ _ hy, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j l => fderiv ℝ (g.D i j l) ((A.patch i).chart s)
    (A.basis j) * a.α i ((A.patch i).chart s) (A.basis l))]
  simp only [← Finset.sum_mul, g.closed i _ _ hy, zero_mul, Finset.sum_const_zero, zero_add]
  rfl



/-- Balanced integration for any such one-form. -/
theorem localized (ρ : S → ℝ) (h : ∀ i s, s ∈ (A.patch i).chart.source → ρ s = a.trace i s) :
    LocalizedDifferential μ ν ρ := by
  have hd : A.HasDivergence a.V ρ :=
    ⟨a.regular, fun i s hs => (h i s hs).trans (a.div_eq i s hs).symm⟩
  exact hd.localized

end Primitive
end NonlinearBKNMorphism.Bochner
