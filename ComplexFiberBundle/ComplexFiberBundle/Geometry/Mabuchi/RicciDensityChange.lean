import ComplexFiberBundle.Geometry.KahlerFibrations.CscKVariationDual
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKAntiTransition
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKCompactPositivity

noncomputable section
open Set Filter
open scoped Classical ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- Symplectic density is multiplied by the absolute real Jacobian.
Use the transposed bilinear form to match the column order in formMatrix. -/
theorem tensor_density_change {A B : Bilinear n} (T : EndR n)
    (h : ∀ v w, A v w = B (T v) (T w)) :
    symplecticDensity A = |T.det| * symplecticDensity B := by
  let L : LinearMap.BilinForm ℝ (Coord n) := {
    toFun := fun v => (B.flip v).toLinearMap
    map_add' := by intro v w; ext x; simp
    map_smul' := by intro r v; ext x; simp }
  let b := realFrame n
  have hB : formMatrix B = LinearMap.BilinForm.toMatrix b L := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hA : formMatrix A = LinearMap.BilinForm.toMatrix b
      (L.comp T.toLinearMap T.toLinearMap) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact h (b j) (b i)
  unfold symplecticDensity
  rw [hA,LinearMap.BilinForm.toMatrix_comp b b,← hB,Matrix.det_mul,
    Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix]
  have hd : T.toLinearMap.det = T.det := rfl
  rw [hd,mul_right_comm,← pow_two,abs_mul,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

private theorem jacobian_smooth {g : Coord n → Coord n} {x : Coord n}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z) :
    ContDiffAt ℂ ∞ (fun z => (fderiv ℂ g z).det) x := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  have hg : ContDiffAt ℂ ∞ g x :=
    (differentiableOn_contDiffOn_complex ho
      (show DifferentiableOn ℂ g U from fun _ hz =>
        DifferentiableAt.differentiableWithinAt (hU hz))).contDiffAt (ho.mem_nhds hx)
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ g) x := hg.fderiv_right (by simp)
  let b := Pi.basisFun ℂ (Fin n)
  let M := fun z => LinearMap.toMatrix b b (fderiv ℂ g z).toLinearMap
  have he : (fun z => (fderiv ℂ g z).det) = fun z => (M z).det :=
    funext fun z => (LinearMap.det_toMatrix b (fderiv ℂ g z).toLinearMap).symm
  rw [he]
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  have hp (s : Finset (Fin n)) : ContDiffAt ℂ ∞ (fun z => ∏ j ∈ s, M z (σ j) j) x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      apply ContDiffAt.mul _ ih
      simp only [M,b,LinearMap.toMatrix_apply,Pi.basisFun_repr]
      exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := b j))) (σ j)
  exact hp _

private theorem jacobian_sq {g : Coord n → Coord n} {x : Coord n}
    (h : DifferentiableAt ℂ g x) :
    |(fderiv ℝ g x).det| = ‖(fderiv ℂ g x).det‖ ^ 2 := by
  rw [h.fderiv_restrictScalars ℝ]
  simp [ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq,abs_pow]

private theorem curvature_scale {f : Coord n → ℝ} {x : Coord n}
    (h : ContDiffAt ℝ ∞ f x) (t : ℝ) (v w : Coord n) :
    curvature (t • f) x v w = t * curvature f x v w := by
  have he : fderiv ℝ (t • f) =ᶠ[𝓝 x] t • fderiv ℝ f := by
    filter_upwards [(h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz
    exact fderiv_const_smul (hz.differentiableAt (by simp)) t
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  unfold curvature
  rw [he.fderiv_eq,fderiv_const_smul (hd.differentiableAt (by simp))]
  simp only [smul_apply,smul_eq_mul]
  ring

private theorem curvature_comp {g : Coord n → Coord n} {f : Coord n → ℝ} {x : Coord n}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z) (hf : ContDiffAt ℝ ∞ f (g x))
    (v w : Coord n) :
    curvature (f ∘ g) x v w = curvature f (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hg := contDiffAt_of_eventually_differentiableAt h
  have dg := hg.differentiableAt (by simp)
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ f) (g x) := hf.fderiv_right (by simp)
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun z => (fderiv ℝ f (g z)).comp (fderiv ℝ g z) := by
    have hf1 : ContDiffAt ℝ 1 f (g x) := hf.of_le (by simp)
    filter_upwards [h,dg.continuousAt.eventually (hf1.eventually (by simp))] with z hz hgz
    exact fderiv_comp z (hgz.differentiableAt (by simp)) (hz.restrictScalars ℝ)
  have h₂ := (((hf'.differentiableAt (by simp)).hasFDerivAt.comp x dg.hasFDerivAt).clm_comp
    (hg'.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
  have hs := hg.isSymmSndFDerivAt (by simp)
  have ht (a b : Coord n) : fderiv ℝ (fderiv ℝ g) x b (Complex.I • a) =
      Complex.I • fderiv ℝ (fderiv ℝ g) x a b := by
    rw [hs.eq b,antiTransition_hess h]
  have h₃ (a b : Coord n) : fderiv ℝ (fderiv ℝ (f ∘ g)) x a b =
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x a b) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x a) (fderiv ℝ g x b) :=
    congrArg (fun L : Bilinear n => L a b) h₂.fderiv
  simp only [curvature,h₃,ht,antiTransition_linear h.self_of_nhds]
  rw [hs.eq w v]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y}

/-- On overlaps the correction to the logarithmic density is
twice the log norm of the nonvanishing holomorphic Jacobian. -/
theorem logDens_change (hΩ : Kahler Ω) (c d : Patch n Y) (x : Coord n)
    (g : Coord n → Coord n) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) :
    let j := fun z => (fderiv ℂ g z).det
    j x ≠ 0 ∧ logDens (Ω c) =ᶠ[𝓝 x]
      (2 * Real.pi) • (height ∘ j) + (logDens (Ω d) ∘ g) := by
  intro j
  have ht := antiTransition_hol c d x g hx hy hg he
  have hm : ∀ᶠ z in 𝓝 x, g z ∈ d.dom := hg.continuousAt.tendsto (d.openDom.mem_nhds hy)
  have h : ∀ᶠ z in 𝓝 x, j z ≠ 0 ∧ logDens (Ω c) z =
      (2 * Real.pi) * height (j z) + logDens (Ω d) (g z) := by
    filter_upwards [ht,he.eventually_nhds,c.openDom.mem_nhds hx,hm] with z hz hez hz' hgz
    have hd := tensor_density_change (fderiv ℝ g z) (hΩ.2 c d z g hz' hgz hz hez)
    rw [jacobian_sq hz] at hd
    have hn : j z ≠ 0 := by
      have hp := localDensity_pos _ (((hΩ.1 c).2.2 z hz').2.2.1)
      intro h0
      change (fderiv ℂ g z).det = 0 at h0
      simp [hd,h0] at hp
    refine ⟨hn,?_⟩
    have hp := localDensity_pos _ (((hΩ.1 d).2.2 (g z) hgz).2.2.1)
    unfold logDens height
    rw [hd,Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) hp.ne',Real.log_pow]
    change (2 : ℕ) * Real.log ‖j z‖ + _ = _
    push_cast
    field_simp [Real.pi_ne_zero]
  exact ⟨h.self_of_nhds.1,h.mono fun _ hz => hz.2⟩

/-- The complex Hessian of the logarithmic density is tensorial. -/
theorem logDens_curv_change (hΩ : Kahler Ω) (c d : Patch n Y) (x : Coord n)
    (g : Coord n → Coord n) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z))
    (v w : Coord n) :
    curv (logDens (Ω c)) x v w =
      curv (logDens (Ω d)) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hn := antiTransition_hol c d x g hx hy hg he
  obtain ⟨hj,hl⟩ := logDens_change hΩ c d x g hx hy hg he
  have hs := jacobian_smooth hn
  have hh := (height_phase_germ hs hj).1
  have hf := density_log_smooth hΩ d hy
  rw [curv_apply,curv_apply]
  refine (curvature_germ hl v w).trans ?_
  have hscale : ContDiffAt ℝ ∞ ((2 * Real.pi) • (height ∘ fun z => (fderiv ℂ g z).det)) x :=
    hh.const_smul (2 * Real.pi)
  rw [curvature_add hscale (hf.comp x (contDiffAt_of_eventually_differentiableAt hn)),
    curvature_scale hh,height_flat hs hj,mul_zero,zero_add]
  exact curvature_comp hn hf v w

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
