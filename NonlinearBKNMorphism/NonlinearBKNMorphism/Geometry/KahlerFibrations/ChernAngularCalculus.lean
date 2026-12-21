import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveSmoothAssembly
import NonlinearBKNMorphism.Geometry.Mabuchi.PotentialClassKernel

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- Real curvature of the local weight exp(−2π f). -/
def curvature (f : Coord n → ℝ) (x v w : Coord n) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) x w (Complex.I • v) -
    fderiv ℝ (fderiv ℝ f) x v (Complex.I • w)) / 2

/-- Real normalized Chern form on an angular chart. A tangent vector has
horizontal coordinate v and velocity s in the real period-one parameter. -/
def connection (f : Coord n → ℝ) (x v : Coord n) (s : ℝ) : ℝ :=
  s - fderiv ℝ f x (Complex.I • v) / 2

variable {x : Coord n} {f g : Coord n → ℝ}

theorem curvature_germ (h : f =ᶠ[𝓝 x] g) (v w : Coord n) :
    curvature f x v w = curvature g x v w := by
  unfold curvature
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq]

theorem curvature_type (h : ContDiffAt ℝ ∞ f x) (v w : Coord n) :
    curvature f x (Complex.I • v) (Complex.I • w) = curvature f x v w := by
  simp only [curvature,smul_smul,Complex.I_mul_I,neg_smul,one_smul,
    map_neg,h.isSymmSndFDerivAt (by simp) (Complex.I • v) w,
    h.isSymmSndFDerivAt (by simp) (Complex.I • w) v]
  ring

theorem derivative_connection (h : ContDiffAt ℝ ∞ f x) (v w : Coord n) (s : ℝ) :
    fderiv ℝ (fun z => connection f z v s) x w =
      -(fderiv ℝ (fderiv ℝ f) x w (Complex.I • v) / 2) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  have hh := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Complex.I • v) x (𝕜 := ℝ))
  have he := (hh.const_smul (2 : ℝ)⁻¹).const_sub s
  unfold connection
  simp only [div_eq_inv_mul]
  refine (DFunLike.congr_fun he.fderiv w).trans ?_
  simp

theorem connection_curvature (h : ContDiffAt ℝ ∞ f x)
    (v w : Coord n) (s t : ℝ) :
    fderiv ℝ (fun z => connection f z w t) x v -
      fderiv ℝ (fun z => connection f z v s) x w = curvature f x v w := by
  rw [derivative_connection h,derivative_connection h,curvature]
  ring

theorem connection_add (h : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (v : Coord n) :
    connection (f + g) x v 0 = connection f x v 0 + connection g x v 0 := by
  unfold connection
  rw [fderiv_add (h.differentiableAt (by simp)) (hg.differentiableAt (by simp)), add_apply]
  ring

theorem curvature_add (h : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (v w : Coord n) :
    curvature (f + g) x v w = curvature f x v w + curvature g x v w := by
  have he : fderiv ℝ (f + g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [(h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz hz'
    exact fderiv_add (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  have hd' : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  unfold curvature
  rw [he.fderiv_eq, fderiv_add (hd.differentiableAt (by simp)) (hd'.differentiableAt (by simp))]
  simp only [add_apply]
  ring


theorem curvature_sub (h : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (v w : Coord n) :
    curvature (f - g) x v w = curvature f x v w - curvature g x v w := by
  have he := curvature_add (show ContDiffAt ℝ ∞ (f-g) x from h.sub hg) hg v w
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

def height (u : ℂ) : ℝ := Real.log ‖u‖ / Real.pi

def angleVector (a t : ℝ) : ℂ :=
  Complex.exp ((Real.pi * a : ℝ) - (2 * Real.pi * t : ℝ) * Complex.I)

theorem height_mul {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    height (u*v) = height u + height v := by
  rw [height,height,height,norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hu)
    (norm_ne_zero_iff.mpr hv),add_div]

theorem height_exp (a : ℝ) : height (Real.exp (Real.pi * a)) = a := by
  rw [height,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp,
    mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- A nonvanishing holomorphic multiplier admits a holomorphic logarithm
near each point, including points on the principal branch cut. -/
theorem log_germ {u : Coord n → ℂ} (hu : ContDiffAt ℂ ∞ u x) (hn : u x ≠ 0) :
    ∃ l : Coord n → ℂ, ContDiffAt ℂ ∞ l x ∧ ∀ᶠ z in 𝓝 x, u z = Complex.exp (l z) := by
  let r := fun z => u z / u x
  have hr : ContDiffAt ℂ ∞ r x := hu.div_const _
  have hx : r x ∈ Complex.slitPlane := by
    simpa only [r,div_self hn] using Complex.one_mem_slitPlane
  refine ⟨fun z => Complex.log (u x) + Complex.log (r z),contDiffAt_const.add
    ((Complex.contDiffAt_log hx).comp x hr),?_⟩
  filter_upwards [hu.continuousAt.eventually_ne hn] with z hz
  rw [Complex.exp_add,Complex.exp_log hn,Complex.exp_log (div_ne_zero hz hn)]
  exact (mul_div_cancel₀ _ hn).symm

def phase (l : Coord n → ℂ) (z : Coord n) : ℝ :=
  - (l z).im / (2 * Real.pi)

theorem exp_height_phase (l : Coord n → ℂ) (x : Coord n) :
    angleVector (height (Complex.exp (l x))) (phase l x) = Complex.exp (l x) := by
  unfold angleVector height phase
  rw [Complex.norm_exp,Real.log_exp,mul_div_cancel₀ _ Real.pi_ne_zero,
    mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  simp [Complex.re_add_im]

private theorem logarithm_CR {l : Coord n → ℂ} (hl : DifferentiableAt ℂ l x) (v : Coord n) :
    connection (fun z => (l z).re / Real.pi) x v 0 =
      - fderiv ℝ (phase l) x v := by
  have hd := hl.hasFDerivAt.restrictScalars ℝ
  have ha := (Complex.reCLM.hasFDerivAt.comp x hd).const_smul (Real.pi)⁻¹
  have hb := ((Complex.imCLM.hasFDerivAt.comp x hd).neg).const_smul (2 * Real.pi)⁻¹
  unfold connection phase
  simp only [div_eq_inv_mul]
  change 0 - 2⁻¹ * fderiv ℝ (Real.pi⁻¹ • (Complex.reCLM ∘ l)) x (Complex.I • v) =
    -fderiv ℝ ((2 * Real.pi)⁻¹ • -(Complex.imCLM ∘ l)) x v
  rw [ha.fderiv,hb.fderiv]
  simp [map_smul]
  ring

theorem angleVector_mul (a b t s : ℝ) :
    angleVector a t * angleVector b s = angleVector (a+b) (t+s) := by
  unfold angleVector
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem angleVector_eq_iff (a t s : ℝ) :
    angleVector a t = angleVector a s ↔ ∃ m : ℤ, t = s + m := by
  unfold angleVector
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨-m, ?_⟩
    have hh := congrArg Complex.im hm
    simp at hh
    push_cast
    apply mul_left_cancel₀ (by positivity : (2:ℝ) * Real.pi ≠ 0)
    linarith
  · rintro ⟨m,rfl⟩
    refine ⟨-m,?_⟩
    push_cast
    ring

theorem height_phase_germ {u : Coord n → ℂ} (hu : ContDiffAt ℂ ∞ u x) (hn : u x ≠ 0) :
    ContDiffAt ℝ ∞ (height ∘ u) x ∧ ∃ b : Coord n → ℝ, ContDiffAt ℝ ∞ b x ∧
      (∀ᶠ z in 𝓝 x, angleVector (height (u z)) (b z) = u z) ∧
      ∀ᶠ z in 𝓝 x, ∀ v, connection (height ∘ u) z v 0 = -fderiv ℝ b z v := by
  obtain ⟨l,hl,he⟩ := log_germ hu hn
  have hf : height ∘ u =ᶠ[𝓝 x] fun z => (l z).re / Real.pi := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,hz,height,Complex.norm_exp,Real.log_exp]
  have hh := hl.restrict_scalars ℝ
  refine ⟨(((Complex.reCLM.contDiff.contDiffAt.comp x hh).div_const
    Real.pi)).congr_of_eventuallyEq hf,phase l,
    ((Complex.imCLM.contDiff.contDiffAt.comp x hh).neg.div_const _),?_,?_⟩
  · filter_upwards [he] with z hz
    rw [hz,exp_height_phase]
  · filter_upwards [hf.eventuallyEq_nhds,
      (hl.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz hz' v
    rw [connection,hz.fderiv_eq]
    exact logarithm_CR (hz'.differentiableAt (by simp)) v

theorem height_flat {u : Coord n → ℂ} (hu : ContDiffAt ℂ ∞ u x) (hn : u x ≠ 0)
    (v w : Coord n) : curvature (height ∘ u) x v w = 0 := by
  obtain ⟨hf,b,hb,_,he⟩ := height_phase_germ hu hn
  have hh (a d : Coord n) : fderiv ℝ (fun z => connection (height ∘ u) z a 0) x d =
      - fderiv ℝ (fderiv ℝ b) x d a := by
    have he' : (fun z => connection (height ∘ u) z a 0) =ᶠ[𝓝 x]
        fun z => -fderiv ℝ b z a := he.mono (fun _ hz => hz a)
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ b) x := hb.fderiv_right (by simp)
    have h := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const a x (𝕜 := ℝ))
    rw [he'.fderiv_eq]
    refine (DFunLike.congr_fun h.neg.fderiv d).trans ?_
    simp
  rw [← connection_curvature hf _ _ 0 0,hh,hh,hb.isSymmSndFDerivAt (by simp) v w,sub_self]

/-- In angular coordinates the multiplier translates the period-one
fiber variable by b. Its derivative sends (v,s) to (v,s+db(v)). -/
def PreservesAt (f g : Coord n → ℝ) (u : Coord n → ℂ) (x : Coord n) : Prop :=
  ∃ b : Coord n → ℝ, ContDiffAt ℝ ∞ b x ∧
    (∀ᶠ z in 𝓝 x, ∀ t, u z * angleVector (f z) t = angleVector (g z) (t + b z)) ∧
    ∀ v s, connection g x v (s + fderiv ℝ b x v) = connection f x v s

theorem unitary_change {u : Coord n → ℂ} (hu : ContDiffAt ℂ ∞ u x) (hn : u x ≠ 0)
    (hf : ContDiffAt ℝ ∞ f x) (he : g =ᶠ[𝓝 x] f + height ∘ u) :
    PreservesAt f g u x := by
  obtain ⟨hh,b,hb,hv,hc⟩ := height_phase_germ hu hn
  refine ⟨b,hb,?_,fun v s => ?_⟩
  · filter_upwards [he,hv] with z hz hz' t
    rw [hz,Pi.add_apply,Function.comp_apply,mul_comm,← angleVector_mul,hz']
  · have ht := connection_add hf hh v
    rw [hc.self_of_nhds v] at ht
    unfold connection at ht ⊢
    rw [he.fderiv_eq]
    linarith
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
