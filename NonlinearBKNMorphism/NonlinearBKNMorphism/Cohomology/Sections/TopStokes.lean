import NonlinearBKNMorphism.Cohomology.Sections.TopDual
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# Stokes for a top form on a metric volume atlas

Contract a nowhere vanishing top form with a vector field. In a chart
the signed complementary coefficients are precisely the weighted
coordinates of that field, up to the locally constant orientation sign.
The exterior derivative is then the divergence already integrated by
the volume atlas.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold ContDiff Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] {d k : ℕ}

/-- Chart representative of a field of alternating forms. -/
def fieldIn (τ : S → B [⋀^Fin k]→L[ℝ] ℝ) (p : S) (y : B) : B [⋀^Fin k]→L[ℝ] ℝ :=
  let c := chartAt B p
  (τ (c.symm y)).compContinuousLinearMap (D B B c.symm y)

section Coordinates

variable (b : Module.Basis (Fin (d+1)) ℝ B)
    {τ : B → B [⋀^Fin d]→L[ℝ] ℝ}
    {x : B} {u : Fin (d+1) → B → ℝ} {a : ℝ}

private theorem signed_derivative
    (he : ∀ᶠ z in 𝓝 x, ∀ j : Fin (d+1), u j z =
      a * ((-1:ℝ)^j.val * τ z (b ∘ j.succAbove)))
    (hs : ContDiffAt ℝ 1 τ x) :
    (∀ j, ContDiffAt ℝ 1 (u j) x) ∧
      (∑ j, fderiv ℝ (u j) x (b j)) = a * extDeriv τ x b := by
  have h (j : Fin (d+1)) : u j =ᶠ[𝓝 x] (a * (-1:ℝ)^j.val) •
      (fun z => τ z (b ∘ j.succAbove)) := by
    filter_upwards [he] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]
  constructor
  · intro j
    have hs' := (ContinuousAlternatingMap.apply ℝ B ℝ (b ∘ j.succAbove)).contDiff.contDiffAt
      (n := 1) (x := τ x)
    exact (contDiffAt_const.smul (hs'.comp x hs)).congr_of_eventuallyEq (h j)
  · rw [extDeriv_apply (hs.differentiableAt (by simp)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h j).fderiv_eq, fderiv_const_smul_field]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul, mul_assoc, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl

end Coordinates

variable [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    (g : MetricTensor B S) (b : Module.Basis (Fin (d+1)) ℝ B) (n : ℕ)
    (α : S → B [⋀^Fin (d+1)]→L[ℝ] ℝ)
    (σ : S → B [⋀^Fin d]→L[ℝ] ℝ)

local notation "A" => g.atlas b n

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S] [FiniteDimensional ℝ B] in
private theorem field_dual_coord (p s : S) (hs : s ∈ (chartAt B p).source)
    (V : B) (hV : ∀ v : Fin d → B, σ s v = α s (Fin.cons V v)) (j : Fin (d+1)) :
    let c := chartAt B p
    (-1:ℝ)^j.val * fieldIn σ p (c s) (b ∘ j.succAbove) =
      b.coord j (D B B c s V) * fieldIn α p (c s) b := by
  let c := chartAt B p
  have ha : D B B c.symm (c s) (D B B c s V) = V :=
    DFunLike.congr_fun (anchor_at c s hs contMDiffOn_chart contMDiffOn_chart_symm) V
  refine topDual_coord b (fieldIn α p (c s)) (fieldIn σ p (c s)) (D B B c s V) ?_ j
  intro v
  unfold fieldIn
  dsimp only
  rw [c.left_inv hs, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hV]
  congr 1
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact ha.symm
  · rfl

variable (ht : ∀ p y, y ∈ (chartAt B p).target →
    ContinuousAt (fun z => fieldIn α p z b) y ∧
      |fieldIn α p y b| = g.density b n p ((chartAt B p).symm y))
    (hs : ∀ p y, y ∈ (chartAt B p).target → ContDiffAt ℝ 1 (fieldIn σ p) y)
    (ρ : S → ℝ)
    (hd : ∀ p y, y ∈ (chartAt B p).target →
      extDeriv (fieldIn σ p) y b = ρ ((chartAt B p).symm y) * fieldIn α p y b)

include ht hs hd in
/-- Scalar Stokes for a top form in a specified metric volume. -/
theorem exact_top_integral :
    Integrable ρ (g.volume b n) ∧ (∫ s, ρ s ∂g.volume b n) = 0 := by
  have nonzero (p : S) (y : B) (hy : y ∈ (chartAt B p).target) : fieldIn α p y b ≠ 0 := by
    rw [← abs_pos, (ht p y hy).2]
    exact g.density_pos b n p _ ((chartAt B p).map_target hy)
  have ha (s : S) : α s b ≠ 0 := by
    let c := chartAt B s
    have h := nonzero s _ (c.map_source (mem_chart_source _ _))
    unfold fieldIn at h
    dsimp only at h
    rw [c.left_inv (mem_chart_source _ _),
      ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
    intro hz
    exact h (by
      rw [show ∀ v, α s v = α s b * b.det v from fun v =>
        DFunLike.congr_fun ((α s).toAlternatingMap.eq_smul_basis_det b) v, hz, zero_mul])
  choose V hV using fun s => topDual_exists b (α s) (ha s) (σ s)
  have eq (i : Fin (A).count) (y : B) (hy : y ∈ ((A).patch i).chart.target) :
      let p := (g.cover b n).index i
      (∀ j, ContDiffAt ℝ 1 ((A).weighted V i j) y) ∧
      (∑ j, fderiv ℝ ((A).weighted V i j) y (b j)) =
        ρ ((chartAt B p).symm y) * g.density b n p ((chartAt B p).symm y) := by
    let p := (g.cover b n).index i
    let c := chartAt B p
    let f := fun z => fieldIn α p z b
    let a := if 0 < f y then (1:ℝ) else -1
    have sign : ∀ᶠ z in 𝓝 y, |f z| = a * f z := by
      rcases lt_or_gt_of_ne (nonzero p y hy) with h | h
      · filter_upwards [(ht p y hy).1.eventually (gt_mem_nhds h)] with z hz
        rw [abs_of_neg hz, show a = -1 from ite_eq_right (not_lt.mpr h.le), neg_one_mul]
      · filter_upwards [(ht p y hy).1.eventually (lt_mem_nhds h)] with z hz
        rw [abs_of_pos hz, show a = 1 from ite_eq_left h, one_mul]
    have he : ∀ᶠ z in 𝓝 y, ∀ j : Fin (d+1), (A).weighted V i j z =
        a * ((-1:ℝ)^j.val * fieldIn σ p z (b ∘ j.succAbove)) := by
      filter_upwards [sign, c.open_target.mem_nhds hy] with z hz hm
      intro j
      have hx := c.map_target hm
      have hj : ((A).patch i).jac (c.symm z) = (g.density b n p (c.symm z))⁻¹ :=
        indicator_of_mem hx _
      have hv := field_dual_coord b α σ p _ hx _ (hV (c.symm z)) j
      dsimp only at hv
      rw [c.right_inv hm] at hv
      change b.coord j (D B B c (c.symm z) (V (c.symm z))) /
        ((A).patch i).jac (c.symm z) = _
      rw [hj, div_inv_eq_mul, ← (ht p z hm).2, hz, hv]
      unfold f
      ring
    have q := signed_derivative b he (hs p y hy)
    refine ⟨q.1, q.2.trans ?_⟩
    rw [hd p y hy, ← (ht p y hy).2, sign.self_of_nhds]
    ring
  have hh : (A).HasDivergence V ρ := by
    refine ⟨fun i j y hy => (eq i y hy).1 j, ?_⟩
    intro i s hx
    let p := (g.cover b n).index i
    let c := chartAt B p
    have hj : ((A).patch i).jac s = (g.density b n p s)⁻¹ := indicator_of_mem hx _
    have h := (eq i (c s) (c.map_source hx)).2
    rw [c.left_inv hx] at h
    change ρ s = ((A).patch i).jac s * ∑ j, fderiv ℝ ((A).weighted V i j) (c s) (b j)
    rw [h, hj, mul_comm (ρ s), inv_mul_cancel_left₀ (g.density_pos b n p s hx).ne']
  exact hh.stokes

end NonlinearBKNMorphism.Bochner

