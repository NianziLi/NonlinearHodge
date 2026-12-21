import Mathlib.LinearAlgebra.Trace
import NonlinearBKNMorphism.Analysis.Integration.SymplecticDensity
import NonlinearBKNMorphism.Analysis.Integration.HorizontalTrace

/-!
# Lifting the balanced columns to a symplectic fibration

A horizontal lift of a density-weighted base column has a vertical
Jacobian. Its trace cancels the derivative of the vertical density by
the mixed part of the closedness equation. Multiplication by this
density thus produces a divergence-free column in total coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Filter Coupling
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ}

section Coordinates
variable [FiniteDimensional ℝ E]

/-- Product rule in an arbitrary real coordinate basis. -/
theorem column_divergence (a : Module.Basis (Fin n) ℝ E)
    {L : E → E} {ρ : E → ℝ} {x : E} (hρ : DifferentiableAt ℝ ρ x)
    (hL : DifferentiableAt ℝ L x) :
    (∑ j, fderiv ℝ (fun y => ρ y * a.repr (L y) j) x (a j)) =
      fderiv ℝ ρ x (L x) + ρ x * ∑ j, a.repr (fderiv ℝ L x (a j)) j := by
  have term (j : Fin n) :
      fderiv ℝ (fun y => ρ y * a.repr (L y) j) x (a j) =
        a.repr (L x) j * fderiv ℝ ρ x (a j) + ρ x * a.repr (fderiv ℝ L x (a j)) j := by
    let c := (a.coord j).toContinuousLinearMap
    have hp := hρ.hasFDerivAt.mul (c.hasFDerivAt.comp x hL.hasFDerivAt)
    change fderiv ℝ (ρ * (c ∘ L)) x (a j) =
      c (L x) * fderiv ℝ ρ x (a j) + ρ x * c (fderiv ℝ L x (a j))
    rw [hp.fderiv]
    simp [add_comm]
  have repr := congrArg (fderiv ℝ ρ x) (a.sum_repr (L x))
  simp only [map_sum, map_smul, smul_eq_mul] at repr
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, repr]

end Coordinates

variable {B X : Type*} [MeasurableSpace E]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : Measure X} {ν : Measure E}
    {A : VolumeAtlas μ ν}
    {U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,E) x}

/-- Coordinate data on the total space. Each L is the lift of a base
column including the base density. The trace condition says that the
projected column has zero divergence. The block M is the derivative
in the constant vertical coordinate vectors e. The inverse identity
is the pointwise relation with the chosen pairs of lifted vectors. -/
structure SymplecticColumns (A : VolumeAtlas μ ν) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] (m k : ℕ) (U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,E) x) where
  b : Module.Basis (Fin m) ℝ B
  v : Fin A.count → X → Fin n → B
  w : Fin A.count → X → Fin n → B
  L : Fin A.count → Fin m → E → E
  ρ : Fin A.count → E → ℝ
  Ω : Fin A.count → E → TwoForm E
  e : Fin A.count → Fin k → E
  M : Fin A.count → Fin m → E → Matrix (Fin k) (Fin k) ℝ
  lift_smooth : ∀ i l y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (L i l) y
  density_smooth : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (ρ i) y
  form_diff : ∀ i y, y ∈ (A.patch i).chart.target → DifferentiableAt ℝ (Ω i) y
  positive : ∀ i y, y ∈ (A.patch i).chart.target → 0 < ρ i y
  volume : ∀ i y, y ∈ (A.patch i).chart.target → ρ i y ^ 2 = (verticalMatrix (e i) (Ω i y)).det
  mixed : ∀ i l y, y ∈ (A.patch i).chart.target → ∀ j r,
    extDeriv (Ω i) y ![L i l y, e i j, e i r] = 0
  orthogonal : ∀ i l y, y ∈ (A.patch i).chart.target → ∀ j, Ω i y ![L i l y, e i j] = 0
  vertical : ∀ i l y, y ∈ (A.patch i).chart.target → ∀ j,
    fderiv ℝ (L i l) y (e i j) = ∑ r, M i l y r j • e i r
  trace : ∀ i l y, y ∈ (A.patch i).chart.target →
    (∑ j, A.basis.repr (fderiv ℝ (L i l) y (A.basis j)) j) = (M i l y).trace
  inverse : ∀ i x, x ∈ (A.patch i).chart.source → ∀ T : E →L[ℝ] B →L[ℝ] ℝ,
    (A.patch i).jac x * ρ i ((A.patch i).chart x) *
        (∑ l, T (L i l ((A.patch i).chart x)) (b l)) =
      ∑ r, (T (A.coordVector (fun y => U y r) i x) (w i x r) -
             T (A.coordVector (fun y => W y r) i x) (v i x r))

namespace SymplecticColumns
variable (F : SymplecticColumns A B m k U W)

/-- The vertical part of the divergence is canceled by the variation
of the density in the direction of each lifted base column. -/
theorem conservation (i : Fin A.count) (l : Fin m) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    fderiv ℝ (F.ρ i) y (F.L i l y) + F.ρ i y * (F.M i l y).trace = 0 := by
  have nh := (A.patch i).chart.open_target.eventually_mem hy
  exact liouville_density_of_closed (F.e i) (F.M i l y)
    ((F.density_smooth i y hy).differentiableAt one_ne_zero) (F.form_diff i y hy)
    ((F.lift_smooth i l y hy).differentiableAt one_ne_zero) (F.positive i y hy).ne'
    (nh.mono (F.volume i)) (F.mixed i l y hy) (nh.mono (F.orthogonal i l))
    (F.vertical i l y hy)

def column (i : Fin A.count) (j : Fin A.dim) (l : Fin m) (y : E) : ℝ :=
  F.ρ i y * A.basis.repr (F.L i l y) j

variable [FiniteDimensional ℝ E]

theorem closed (i : Fin A.count) (l : Fin m) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    ∑ j, fderiv ℝ (F.column i j l) y (A.basis j) = 0 := by
  unfold column
  rw [column_divergence A.basis ((F.density_smooth i y hy).differentiableAt one_ne_zero)
    ((F.lift_smooth i l y hy).differentiableAt one_ne_zero), F.trace i l y hy]
  exact F.conservation i l y hy

/-- Construct the balance needed for integration by parts on the total
space from the vertical form and the lifted base columns. -/
def toBalance : HorizontalBalance A B m U W where
  b := F.b
  D := F.column
  v := F.v
  w := F.w
  smooth i j l y hy := (F.density_smooth i y hy).mul
    ((A.basis.coord j).toContinuousLinearMap.contDiff.contDiffAt.comp y (F.lift_smooth i l y hy))
  closed := F.closed
  inverse := by
    intro i x hx T
    let y := (A.patch i).chart x
    have key (l : Fin m) :
        (∑ j, F.column i j l y * T (A.basis j) (F.b l)) = F.ρ i y * T (F.L i l y) (F.b l) := by
      have h := congrArg (fun u => T u (F.b l)) (A.basis.sum_repr (F.L i l y))
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at h
      simp only [column, mul_assoc, ← Finset.mul_sum, h]
    change (A.patch i).jac x * (∑ j, ∑ l, F.column i j l y * T (A.basis j) (F.b l)) = _
    rw [Finset.sum_comm]
    simp only [key, ← Finset.mul_sum, ← mul_assoc]
    exact F.inverse i x hx T

end SymplecticColumns
variable {S : Type*} [MeasurableSpace B]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {g : Balanced A₀ n} {f : X → S}

/-- A symplectic lift of a balanced base atlas in adapted coordinates.
The chart projections, the product of the two volume densities and the
lift of each frame vector are compared at order zero. -/
structure LiftedAtlas (A : VolumeAtlas μ ν) (g : Balanced A₀ n) (f : X → S)
    (k : ℕ) (U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,E) x) where
  idx : Fin A.count → Fin A₀.count
  π : Fin A.count → E →L[ℝ] B
  h : Fin A.count → E → B →L[ℝ] E
  e : ∀ i, Module.Basis (Fin k) ℝ (LinearMap.ker (π i).toLinearMap)
  ρ : Fin A.count → E → ℝ
  Ω : Fin A.count → E → TwoForm E
  maps : ∀ i x, x ∈ (A.patch i).chart.source → f x ∈ (A₀.patch (idx i)).chart.source
  projects : ∀ i x, x ∈ (A.patch i).chart.source →
    π i ((A.patch i).chart x) = (A₀.patch (idx i)).chart (f x)
  jac : ∀ i x, x ∈ (A.patch i).chart.source →
    (A.patch i).jac x * ρ i ((A.patch i).chart x) = (A₀.patch (idx i)).jac (f x)
  split : ∀ i y, y ∈ (A.patch i).chart.target → ∀ b, π i (h i y b) = b
  lift_smooth : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (h i) y
  density_smooth : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (ρ i) y
  form_diff : ∀ i y, y ∈ (A.patch i).chart.target → DifferentiableAt ℝ (Ω i) y
  positive : ∀ i y, y ∈ (A.patch i).chart.target → 0 < ρ i y
  volume : ∀ i y, y ∈ (A.patch i).chart.target →
    ρ i y ^ 2 = (verticalMatrix (fun j => (e i j).val) (Ω i y)).det
  mixed : ∀ i y, y ∈ (A.patch i).chart.target → ∀ b j r,
    extDeriv (Ω i) y ![h i y b, (e i j).val, (e i r).val] = 0
  orthogonal : ∀ i y, y ∈ (A.patch i).chart.target → ∀ b j, Ω i y ![h i y b, (e i j).val] = 0
  first : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
    A.coordVector (fun y => U y r) i x = h i ((A.patch i).chart x) (g.v (idx i) (f x) r)
  second : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
    A.coordVector (fun y => W y r) i x = h i ((A.patch i).chart x) (g.w (idx i) (f x) r)

section Trace
omit [MeasurableSpace E] [MeasurableSpace B]

/-- Complementary component of an endomorphism, in the kernel of the
projection. The definition is total, also outside the chart. -/
private def verticalPart (π : E →ₗ[ℝ] B) (h : B →ₗ[ℝ] E) (D : E →ₗ[ℝ] E) :
    E →ₗ[ℝ] LinearMap.ker π :=
  (LinearMap.ker π).subtype.leftInverse.comp (D - h.comp (π.comp D))

private theorem verticalPart_val {π : E →ₗ[ℝ] B} {h : B →ₗ[ℝ] E}
    (split : ∀ b, π (h b) = b) (D : E →ₗ[ℝ] E) (u : E) :
    (verticalPart π h D u).val = D u - h (π (D u)) := by
  let v : LinearMap.ker π := ⟨D u - h (π (D u)), LinearMap.mem_ker.mpr
    (by rw [map_sub, split, sub_self])⟩
  exact congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj (LinearMap.ker π).ker_subtype v)

private theorem split_trace [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    {π : E →ₗ[ℝ] B} {h : B →ₗ[ℝ] E}
    (split : ∀ b, π (h b) = b) (D : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E D = LinearMap.trace ℝ B ((π.comp D).comp h) +
      LinearMap.trace ℝ _ ((verticalPart π h D).comp (LinearMap.ker π).subtype) := by
  have eq : h.comp (π.comp D) + (LinearMap.ker π).subtype.comp (verticalPart π h D) = D := by
    apply LinearMap.ext
    intro u
    change h (π (D u)) + (verticalPart π h D u).val = D u
    rw [verticalPart_val split, add_sub_cancel]
  rw [← LinearMap.trace_comp_comm' (π.comp D) h,
    ← LinearMap.trace_comp_comm' (verticalPart π h D) (LinearMap.ker π).subtype,
    ← map_add, eq]

end Trace

namespace LiftedAtlas
variable (F : LiftedAtlas A g f k U W)

/-- Horizontal lift of the l-th column of the density-weighted inverse
base form. The factor from the vertical density is added later. -/
def lifted (i : Fin A.count) (l : Fin A₀.dim) (y : E) : E :=
  F.h i y (∑ j, g.D (F.idx i) j l (F.π i y) • A₀.basis j)

theorem target (i : Fin A.count) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    F.π i y ∈ (A₀.patch (F.idx i)).chart.target := by
  have hx := (A.patch i).chart.map_target hy
  have pr := F.projects i _ hx
  rw [(A.patch i).chart.right_inv hy] at pr
  rw [pr]
  exact (A₀.patch (F.idx i)).chart.map_source (F.maps _ _ hx)

theorem lifted_smooth (i : Fin A.count) (l : Fin A₀.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) : ContDiffAt ℝ 1 (F.lifted i l) y := by
  exact (F.lift_smooth i y hy).clm_apply (ContDiffAt.sum fun j _ =>
    ((g.smooth (F.idx i) j l _ (F.target i y hy)).comp y
      (F.π i).contDiff.contDiffAt).smul contDiffAt_const)

/-- The derivative of a projected column is computed on base
coordinates. No derivative of a choice of lift enters it. -/
theorem projected_derivative [FiniteDimensional ℝ B]
    (i : Fin A.count) (j l : Fin A₀.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) (u : E) :
    A₀.basis.repr (F.π i (fderiv ℝ (F.lifted i l) y u)) j =
      fderiv ℝ (g.D (F.idx i) j l) (F.π i y) (F.π i u) := by
  let c := (A₀.basis.coord j).toContinuousLinearMap
  have he : c ∘ (F.π i ∘ F.lifted i l) =ᶠ[𝓝 y]
      g.D (F.idx i) j l ∘ F.π i := by
    filter_upwards [(A.patch i).chart.open_target.mem_nhds hy] with z hz
    simp only [Function.comp_apply, lifted, F.split i z hz, map_sum, map_smul]
    simp [c, Module.Basis.coord_apply, Finsupp.single_apply]
  have d := he.fderiv_eq (𝕜 := ℝ)
  have dl := (F.lifted_smooth i l y hy).differentiableAt one_ne_zero
  rw [fderiv_comp y c.differentiableAt ((F.π i).differentiableAt.comp y dl), c.fderiv,
    fderiv_comp y (F.π i).differentiableAt dl,
    fderiv_comp y ((g.smooth (F.idx i) j l _ (F.target i y hy)).differentiableAt one_ne_zero)
      (F.π i).differentiableAt, (F.π i).fderiv, (F.π i).fderiv] at d
  exact DFunLike.congr_fun d u

/-- Vertical Jacobian in the kernel basis. -/
def block (i : Fin A.count) (l : Fin A₀.dim) (y : E) : Matrix (Fin k) (Fin k) ℝ :=
  LinearMap.toMatrix (F.e i) (F.e i)
    ((verticalPart (F.π i).toLinearMap (F.h i y).toLinearMap
      (fderiv ℝ (F.lifted i l) y).toLinearMap).comp (LinearMap.ker (F.π i).toLinearMap).subtype)

theorem vertical [FiniteDimensional ℝ B] (i : Fin A.count) (l : Fin A₀.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) (j : Fin k) :
    fderiv ℝ (F.lifted i l) y (F.e i j).val = ∑ r, F.block i l y r j • (F.e i r).val := by
  have z : F.π i (F.e i j).val = 0 := (F.e i j).property
  have hz : F.π i (fderiv ℝ (F.lifted i l) y (F.e i j).val) = 0 := by
    apply A₀.basis.repr.injective
    ext r
    rw [F.projected_derivative i r l y hy, z, map_zero, map_zero, Finsupp.zero_apply]
  let D := (fderiv ℝ (F.lifted i l) y).toLinearMap
  let v := verticalPart (F.π i).toLinearMap (F.h i y).toLinearMap D (F.e i j).val
  have h : v.val = fderiv ℝ (F.lifted i l) y (F.e i j).val := by
    rw [show v.val = _ from verticalPart_val (π := (F.π i).toLinearMap)
      (h := (F.h i y).toLinearMap) (F.split i y hy) D (F.e i j).val]
    change _ - F.h i y (F.π i (fderiv ℝ (F.lifted i l) y (F.e i j).val)) = _
    rw [hz, map_zero, sub_zero]
    rfl
  rw [← h]
  have hs := congrArg (LinearMap.ker (F.π i).toLinearMap).subtype ((F.e i).sum_repr v)
  simp only [map_sum, map_smul] at hs
  simp only [block, LinearMap.toMatrix_apply]
  exact hs.symm

theorem trace [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    (i : Fin A.count) (l : Fin A₀.dim) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    (∑ j, A.basis.repr (fderiv ℝ (F.lifted i l) y (A.basis j)) j) = (F.block i l y).trace := by
  let D := (fderiv ℝ (F.lifted i l) y).toLinearMap
  have h := split_trace (π := (F.π i).toLinearMap) (h := (F.h i y).toLinearMap)
    (F.split i y hy) D
  rw [LinearMap.trace_eq_matrix_trace ℝ A.basis, LinearMap.trace_eq_matrix_trace ℝ A₀.basis,
    LinearMap.trace_eq_matrix_trace ℝ (F.e i)] at h
  have h0 : Matrix.trace (LinearMap.toMatrix A₀.basis A₀.basis
      (((F.π i).toLinearMap.comp D).comp (F.h i y).toLinearMap)) = 0 := by
    rw [← g.closed (F.idx i) l _ (F.target i y hy)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    exact (F.projected_derivative i j l y hy (F.h i y (A₀.basis j))).trans
      (congrArg (fderiv ℝ (g.D (F.idx i) j l) (F.π i y)) (F.split i y hy _))
  rw [h0, zero_add] at h
  unfold block
  rw [← h]
  simp [Matrix.trace, LinearMap.toMatrix_apply, D]

/-- The pointwise inverse formula follows from the balanced base
bivector evaluated on a bilinear form precomposed with the lift. -/
theorem inverse (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (T : E →L[ℝ] B →L[ℝ] ℝ) :
    (A.patch i).jac x * F.ρ i ((A.patch i).chart x) *
        (∑ l, T (F.lifted i l ((A.patch i).chart x)) (A₀.basis l)) =
      ∑ r, (T (A.coordVector (fun y => U y r) i x) (g.w (F.idx i) (f x) r) -
             T (A.coordVector (fun y => W y r) i x) (g.v (F.idx i) (f x) r)) := by
  rw [F.jac i x hx]
  have hi := g.inverse (F.idx i) (f x) (F.maps i x hx) (T.comp (F.h i ((A.patch i).chart x)))
  simp only [F.first i x hx, F.second i x hx, lifted, F.projects i x hx, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact hi

/-- The projected lift differentiates to a block triangular map.
The horizontal trace vanishes by the balanced condition on the base.
Neither block of the derivative nor an inverse bivector identity on the
total space is additional input. -/
def toColumns [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] :
    SymplecticColumns A B A₀.dim k U W where
  b := A₀.basis
  v i x := g.v (F.idx i) (f x)
  w i x := g.w (F.idx i) (f x)
  L := F.lifted
  ρ := F.ρ
  Ω := F.Ω
  e i j := (F.e i j).val
  M := F.block
  lift_smooth := F.lifted_smooth
  density_smooth := F.density_smooth
  form_diff := F.form_diff
  positive := F.positive
  volume := F.volume
  mixed i _ y hy := F.mixed i y hy _
  orthogonal i _ y hy := F.orthogonal i y hy _
  vertical := F.vertical
  trace := F.trace
  inverse := F.inverse

/-- Lift the balanced integration argument through a symplectic fibration. -/
def toBalance [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] :
    HorizontalBalance A B A₀.dim U W :=
  F.toColumns.toBalance

end LiftedAtlas

end NonlinearBKNMorphism.Bochner
