import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiStripAlgebra
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

namespace ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}

abbrev Strip (n : ℕ) := ℝ × Coord n

def alongTime (n : ℕ) : Strip n := (1,0)
def alongSpace (x : Coord n) : Strip n := (0,x)
def hess (F : Strip n → ℝ) (q : Strip n) := fderiv ℝ (fderiv ℝ F) q

private lemma deriv_direction {F : Strip n → ℝ} {q : Strip n}
    (hf : ContDiffAt ℝ ∞ F q) (v : Strip n) :
    HasFDerivAt (fun r => fderiv ℝ F r v) ((hess F q).flip v) q := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) q := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q
    (hd.differentiableAt (by simp)).hasFDerivAt

private lemma space_hess {F : Strip n → ℝ} {t : ℝ} {z : Coord n}
    (hf : ContDiffAt ℝ ∞ F (t,z)) (x : Coord n) :
    hess F (t,z) (alongSpace x) (alongSpace x) =
      fderiv ℝ (fderiv ℝ (fun r => F (t,r))) z x x := by
  let G := fun r => F (t,r)
  have hl : ContDiffAt ℝ ∞ G z :=
    hf.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hdl : ContDiffAt ℝ ∞ (fderiv ℝ G) z := hl.fderiv_right (by simp)
  have hs := (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp z
    (hdl.differentiableAt (by simp)).hasFDerivAt
  have he : (fun r => fderiv ℝ G r x) =ᶠ[𝓝 z]
      fun r => fderiv ℝ F (t,r) (alongSpace x) := by
    have ht : Tendsto (fun r => (t,r)) (𝓝 z) (𝓝 (t,z)) :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).continuousAt
    filter_upwards [ht.eventually ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with r hr
    exact DFunLike.congr_fun (((hr.differentiableAt (by simp)).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right t r)).fderiv) x
  have hd := (deriv_direction hf (alongSpace x)).comp z (hasFDerivAt_prodMk_right t z)
  exact DFunLike.congr_fun ((hd.congr_of_eventuallyEq he).unique hs) x

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]

/-- A smooth lift on the closed segment, with the exact time derivatives
and Mabuchi equation of the geodesic potential lifting theorem. -/
structure SegmentSolution (K : KahlerReference n Y) (u v w : ℝ → Y → ℝ) : Prop where
  smooth : Joint n u
  time : ∀ t : Seg, ∀ y : Y,
    HasDerivWithinAt (fun s => u s y) (v t.val y) times t.val ∧
    HasDerivWithinAt (fun s => v s y) (w t.val y) times t.val
  positive : ∀ t : Seg, PositivePotential K (u t.val)
  equation : ∀ t : Seg, ∀ y : Y, w t.val y -
    partialNormSq (kahlerAt K (u t.val) y (chrt n y y)) (spatialD n (v t.val) y) = 0

variable {K : KahlerReference n Y} {u v w : ℝ → Y → ℝ}

def profile (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    (u : ℝ → Y → ℝ) (y : Y) (q : Strip n) : ℝ := u q.1 ((chrt n y).symm q.2)

lemma profile_smooth (hu : Joint n u) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (y : Y) {z : Coord n} (hz : z ∈ (chrt n y).target) :
    ContDiffAt ℝ ∞ (profile n u y) (t,z) :=
  (hu y).contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    ((chrt n y).open_target.mem_nhds hz))

private lemma derivative_time (h : SegmentSolution K u v w)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : Y) {z : Coord n}
    (hz : z ∈ (chrt n y).target) :
    fderiv ℝ (profile n u y) (t,z) (alongTime n) = profile n v y (t,z) := by
  have hf := (profile_smooth h.smooth ht y hz).differentiableAt (by simp)
  have hd := (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t z)).hasDerivAt
  have hs := (h.time ⟨t,ht.1.le,ht.2.le⟩ ((chrt n y).symm z)).1.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  exact hd.unique hs

private lemma time_hess (h : SegmentSolution K u v w)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : Y) :
    let z := chrt n y y
    let H := hess (profile n u y) (t,z)
    H (alongTime n) (alongTime n) = w t y ∧
    ∀ x, H (alongSpace x) (alongTime n) = spatialD n (v t) y x := by
  intro z H
  have ha : y ∈ (chrt n y).source := mem_chart_source _ _
  have hz : z ∈ (chrt n y).target := (chrt n y).map_source ha
  have hd := deriv_direction (profile_smooth h.smooth ht y hz) (alongTime n)
  have he : profile n v y =ᶠ[𝓝 (t,z)]
      fun q => fderiv ℝ (profile n u y) q (alongTime n) := by
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht)
      ((chrt n y).open_target.mem_nhds hz)] with q hq
    exact (derivative_time h hq.1 y hq.2).symm
  have hv := hd.congr_of_eventuallyEq he
  constructor
  · have hq := (hv.comp t (hasFDerivAt_prodMk_left t z)).hasDerivAt
    have hs := (h.time ⟨t,ht.1.le,ht.2.le⟩ ((chrt n y).symm z)).2.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hj : H (alongTime n) (alongTime n) = w t ((chrt n y).symm z) := hq.unique hs
    rw [show (chrt n y).symm z = y from (chrt n y).left_inv ha] at hj
    exact hj
  · intro x
    exact DFunLike.congr_fun (hv.comp z (hasFDerivAt_prodMk_right t z)).fderiv.symm x

def tilt (x : Coord n) : Strip n := (2 : ℝ) • alongTime n - alongSpace x

/-- Twice the Levi form on a direction whose real time component is 2.
The potential is constant in the angular variable. -/
def stripQuadratic (K : KahlerReference n Y) (u : ℝ → Y → ℝ)
    (t : ℝ) (y : Y) (x : Coord n) : ℝ :=
  let z := chrt n y y
  let H := hess (profile n u y) (t,z)
  H (tilt x) (tilt x) +
    H (alongSpace (Complex.I • x)) (alongSpace (Complex.I • x)) +
    2 * K.coeff y z x (Complex.I • x)

/-- The real and angular directional Hessians combine into the spatial
Kähler form. The mixed term is the spatial derivative of the time derivative. -/
theorem stripQuadratic_nonneg_null (h : SegmentSolution K u v w)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : Y) :
    (∀ x, 0 ≤ stripQuadratic K u t y x) ∧ ∃ x, stripQuadratic K u t y x = 0 := by
  let z := chrt n y y
  let H := hess (profile n u y) (t,z)
  let p := spatialD n (v t) y
  let A := kahlerAt K (u t) y z
  let τ : Seg := ⟨t,ht.1.le,ht.2.le⟩
  have hf := profile_smooth h.smooth ht y ((chrt n y).map_source (mem_chart_source _ y))
  obtain ⟨hr,hm⟩ := time_hess h ht y
  have eq : stripQuadratic K u t y =
      fun x => 4 * w t y - 4 * p x + 2 * A x (Complex.I • x) := by
    funext x
    have hs : H (alongTime n) (alongSpace x) = H (alongSpace x) (alongTime n) :=
      hf.isSymmSndFDerivAt (by simp) _ _
    have hx : H (tilt x) (tilt x) =
        4 * w t y - 4 * p x + H (alongSpace x) (alongSpace x) := by
      have hr' : H (alongTime n) (alongTime n) = w t y := hr
      have hm' : H (alongSpace x) (alongTime n) = p x := hm x
      simp only [tilt,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hs,hr',hm']
      ring
    have hz (b : Coord n) : H (alongSpace b) (alongSpace b) =
        fderiv ℝ (fderiv ℝ (u t ∘ (chrt n y).symm)) z b b := space_hess hf b
    change H (tilt x) (tilt x) +
      H (alongSpace (Complex.I • x)) (alongSpace (Complex.I • x)) +
      2 * K.coeff y z x (Complex.I • x) =
      4 * w t y - 4 * p x + 2 * kahlerAt K (u t) y z x (Complex.I • x)
    rw [hx,hz,hz,kahlerAt_diag]
    ring
  rw [eq]
  exact null_direction K (h.positive τ) y p (w t y) (h.equation τ y)

end ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
end
