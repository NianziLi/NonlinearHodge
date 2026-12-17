import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofUpper
import ComplexFiberBundle.Geometry.Mabuchi.StripStrict
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
open private hess_add real_hess from ComplexFiberBundle.Geometry.Mabuchi.RegularizedHessian

namespace Boundary

private theorem strict_spatial (hu : Endpoint Ω u) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) : LocalRoof.Strict (Ω c) (u ∘ c.param) z := by
  intro a ha
  obtain ⟨A,hA,he⟩ := hu.positive
  have hp := ((hA.1 c).2.2 z hz).2.2.1 a ha
  rw [he c z hz] at hp
  unfold ddc at hp
  dsimp only at hp
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,sub_neg_eq_add] at hp
  linarith

/-- There is one positive penalty constant on a compact subset.
Translation of the penalty contributes only an affine function. -/
theorem penalty (hu : Endpoint Ω u) (c : Patch n Y) {K : Set (Coord n)}
    (hk : IsCompact K) (hi : K ⊆ c.dom) :
    ∃ A : ℝ, 0 < A ∧ ∀ y : Coord n, ∃ f : Coord n → ℝ,
      ContDiffOn ℝ ∞ f c.dom ∧ (∀ z ∈ K, LocalRoof.Strict (Ω c) f z) ∧
      f y = u (c.param y) ∧ ∀ z, f z ≤ u (c.param z) - A * ‖z-y‖^2 := by
  let E := Coord n
  let X := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] X := toEuclidean
  let T : E →L[ℝ] X := ‖e.symm.toContinuousLinearMap‖ • e.toContinuousLinearMap
  have ht (z : E) : ‖z‖ ≤ ‖T z‖ := by
    change ‖z‖ ≤ ‖‖e.symm.toContinuousLinearMap‖ • e z‖
    rw [norm_smul,Real.norm_eq_abs,abs_norm]
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e z)
  let q := fun z => ‖T z‖^2
  have hq : ContDiff ℝ ∞ q := T.contDiff.norm_sq ℝ
  have hp := LocalRoof.positive_perturbation c.openDom (hu.base.1 c).1
    (hu.smooth.2 c) (strict_spatial hu c) hq.contDiffOn hk hi
  obtain ⟨a,ha,hs⟩ := ((show ∀ᶠ a : ℝ in 𝓝[<] 0, a < 0 from self_mem_nhdsWithin).and
    (hp.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨-a,neg_pos.mpr ha,fun y => ?_⟩
  let f (z : Coord n) := u (c.param z) + a * q z
  have hf : ContDiffOn ℝ ∞ f c.dom := (hu.smooth.2 c).add (contDiffOn_const.mul hq.contDiffOn)
  let L : Coord n →L[ℝ] ℝ := (-2*a) • (innerSL ℝ (T y)).comp T
  let g (z : Coord n) := f z + (L z + a * q y)
  have eg (z : Coord n) : g z = u (c.param z) + a * ‖T (z-y)‖^2 := by
    change u (c.param z) + a * ‖T z‖^2 + ((-2*a)*inner ℝ (T y) (T z) + a * ‖T y‖^2) = _
    rw [map_sub,norm_sub_sq_real,real_inner_comm (T y)]
    ring
  refine ⟨g,hf.add (L.contDiff.contDiffOn.add contDiffOn_const),?_,?_,?_⟩
  · intro z hz w hw
    unfold g
    rw [affine_hess f (hf.contDiffAt (c.openDom.mem_nhds (hi hz)))]
    exact hs z hz w hw
  · simp [eg]
  · intro z
    rw [eg,neg_mul,sub_neg_eq_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) 2) ha.le)

def barrier (f : Coord n → ℝ) (m b : ℝ) (p : ℝ × Coord n) :=
  f p.2 + p.1 ^ 2 + (m * p.1 + b)

theorem barrier_smooth {f : Coord n → ℝ} {p : ℝ × Coord n} (m b : ℝ)
    (hf : ContDiffAt ℝ ∞ f p.2) : ContDiffAt ℝ ∞ (barrier f m b) p :=
  ((hf.comp p contDiffAt_snd).add (contDiffAt_fst.pow 2)).add
    ((contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const)

theorem barrier_strict {c : Patch n Y} {f : Coord n → ℝ} {p : ℝ × Coord n}
    (hf : ContDiffAt ℝ ∞ f p.2) (hs : LocalRoof.Strict (Ω c) f p.2) (m b : ℝ) :
    StrictMixed Ω c (barrier f m b) p := by
  let E := ℝ × Coord n
  let A := ContinuousLinearMap.snd ℝ ℝ (Coord n)
  let B := ContinuousLinearMap.fst ℝ ℝ (Coord n)
  let L : E →L[ℝ] ℝ := m • B
  let q : ℝ → ℝ := fun t => t^2
  have hq : ContDiff ℝ ∞ q := contDiff_id.pow 2
  have hg : ContDiffAt ℝ ∞ (f ∘ A) p := hf.comp p A.contDiff.contDiffAt
  have hh : ContDiffAt ℝ ∞ (q ∘ B) p := (hq.comp B.contDiff).contDiffAt
  have dq (t : ℝ) : deriv (deriv q) t = 2 := by
    have de : deriv q = (fun t => t * 2) := by
      funext t
      unfold q
      rw [deriv_pow_field]
      ring
    rw [de]
    simp
  have eval (d : E) : fderiv ℝ (fderiv ℝ (barrier f m b)) p d d =
      fderiv ℝ (fderiv ℝ f) p.2 d.2 d.2 + 2 * d.1 ^ 2 := by
    change fderiv ℝ (fderiv ℝ (fun z => (f ∘ A) z + (q ∘ B) z + (L z + b))) p d d = _
    rw [affine_hess _ (hg.add hh),hess_add hg hh]
    simp only [add_apply]
    rw [secondChain f A p hf A.contDiff.contDiffAt,
      secondChain q B p hq.contDiffAt B.contDiff.contDiffAt]
    have ea : fderiv ℝ A = fun _ => A := funext fun _ => A.hasFDerivAt.fderiv
    have eb : fderiv ℝ B = fun _ => B := funext fun _ => B.hasFDerivAt.fderiv
    rw [ea,eb,fderiv_fun_const,fderiv_fun_const]
    change fderiv ℝ f p.2 0 + fderiv ℝ (fderiv ℝ f) p.2 d.2 d.2 +
      (fderiv ℝ q p.1 0 + fderiv ℝ (fderiv ℝ q) p.1 d.1 d.1) = _
    rw [map_zero,map_zero,zero_add,zero_add,real_hess hq,dq]
  intro r s w hne
  rw [eval,eval]
  dsimp only
  by_cases hw : w = 0
  · subst w
    simp only [smul_zero,map_zero] at *
    rcases hne with hr|hs'|hw
    · nlinarith [sq_pos_of_ne_zero hr,sq_nonneg s]
    · nlinarith [sq_pos_of_ne_zero hs',sq_nonneg r]
    · exact (hw rfl).elim
  · linarith [hs w hw,sq_nonneg r,sq_nonneg s]

end Boundary

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
