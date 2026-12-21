import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

noncomputable section
open Filter
open ComplexFiberBundle.Geometry.Mabuchi
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/-- An anti-linear factor paired with a complex-linear one has zero real trace. -/
theorem trace_anti_comp {B L : EndR n} (hl : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    rTrace ((antiPart B).comp L) = 0 := by
  let T := (antiPart B).comp L
  have hj : (J n).comp (T.comp (J n)) = T := by
    apply ContinuousLinearMap.ext
    intro v
    change J n (antiPart B (L (J n v))) = antiPart B (L v)
    have he : L (J n v) = J n (L v) := hl v
    rw [he]
    simp only [antiPart_apply, J_sq, map_neg, map_smul, map_add, neg_neg]
    rw [add_comm]
  have hk : (T.comp (J n)).comp (J n) = -T := by
    apply ContinuousLinearMap.ext
    intro v
    change T (J n (J n v)) = -(T v)
    rw [J_sq,map_neg]
  have tr (A : EndR n) :
      rTrace A = LinearMap.trace ℝ (Coord n) A.toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (realFrame n), Matrix.trace]
    simp only [rTrace, Module.Basis.coord_apply, Matrix.diag_apply, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe]
  have ht : rTrace T = -rTrace T := by
    calc
      _ = rTrace ((J n).comp (T.comp (J n))) := by rw [hj]
      _ = rTrace ((T.comp (J n)).comp (J n)) := by
        rw [tr,tr]
        exact LinearMap.trace_comp_comm' (T.comp (J n)).toLinearMap (J n).toLinearMap
      _ = _ := by rw [hk]; simp [rTrace]
  change rTrace T = 0
  linarith

/-- Agreement of the parametrizations identifies the transition on a
neighborhood with the composite of a patch and a holomorphic inverse. -/
theorem antiTransition_hol (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n)
    (hx : x ∈ c.dom) (hy : g x ∈ d.dom) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z := by
  obtain ⟨r,hr⟩ := d.inverse
  have hp : ∀ᶠ z in 𝓝 x, g z ∈ d.dom := hg.continuousAt.tendsto (d.openDom.mem_nhds hy)
  have eq : g =ᶠ[𝓝 x] r ∘ c.param := by
    filter_upwards [hp,he] with z hz h
    rw [Function.comp_apply,h,(hr (g z) hz).1]
  filter_upwards [eq.eventuallyEq_nhds,c.openDom.mem_nhds hx,hp,he] with z ez hz hyz hez
  have hd := (hr (g z) hyz).2
  rw [← hez] at hd
  exact (mdifferentiableAt_iff_differentiableAt.mp
    (hd.comp z (c.hol z hz))).congr_of_eventuallyEq ez

theorem antiTransition_linear {g : Coord n → Coord n} {x : Coord n}
    (hg : DifferentiableAt ℂ g x) (v : Coord n) :
    fderiv ℝ g x (Complex.I • v) = Complex.I • fderiv ℝ g x v := by
  rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ g x) Complex.I v

/-- Holomorphicity of a Jacobian column implies complex linearity of
the second differential in the varying direction. -/
theorem antiTransition_hess {g : Coord n → Coord n} {x : Coord n}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z) (v w : Coord n) :
    fderiv ℝ (fderiv ℝ g) x (Complex.I • v) w =
      Complex.I • fderiv ℝ (fderiv ℝ g) x v w := by
  have hs := contDiffAt_of_eventually_differentiableAt h
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hs.fderiv_right (by simp)
  have hd := (h1.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  have hc : DifferentiableAt ℂ (fun z => fderiv ℝ g z w) x := by
    refine (differentiableAt_fderiv_apply_of_real_smooth h hs w).congr_of_eventuallyEq ?_
    filter_upwards [h] with z hz
    rw [(hz.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have he := antiTransition_linear hc v
  rw [hd.fderiv] at he
  simpa using he

/-- Differentiating the field law adds a holomorphic Jacobian column,
which drops out on projection to the anti-linear part. -/
theorem antiPart_change {W : Patch n Y → Coord n → Coord n} (hl : PoissonFieldLaw W)
    (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom) (c d : Patch n Y) (x : Coord n)
    (g : Coord n → Coord n) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z))
    (v : Coord n) :
    fderiv ℝ g x (antiPart (fderiv ℝ (W c) x) v) =
      antiPart (fderiv ℝ (W d) (g x)) (fderiv ℝ g x v) := by
  have hn := antiTransition_hol c d x g hx hy hg he
  have hs := contDiffAt_of_eventually_differentiableAt hn
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hs.fderiv_right (by simp)
  have hc := ((hw c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hd := ((hw d).contDiffAt (d.openDom.mem_nhds hy)).differentiableAt (by simp)
  have law : (fun z => fderiv ℝ g z (W c z)) =ᶠ[𝓝 x] W d ∘ g := by
    filter_upwards [hn,he.eventually_nhds,c.openDom.mem_nhds hx,
      hg.continuousAt.tendsto (d.openDom.mem_nhds hy)] with z hz hez hcz hdz
    exact hl c d z g hcz hdz hz hez
  have deriv (w : Coord n) :
      fderiv ℝ (W d) (g x) (fderiv ℝ g x w) =
        fderiv ℝ g x (fderiv ℝ (W c) x w) + fderiv ℝ (fderiv ℝ g) x w (W c x) := by
    have h := ((h1.differentiableAt (by simp)).hasFDerivAt.clm_apply hc.hasFDerivAt).fderiv
    rw [law.fderiv_eq,fderiv_comp x hd (hg.restrictScalars ℝ)] at h
    exact congrArg (fun L : EndR n => L w) h
  rw [antiPart_apply,antiPart_apply,map_smul,map_add,J_apply,J_apply,J_apply,J_apply,
    antiTransition_linear hg, ← antiTransition_linear hg v,deriv,deriv,
    antiTransition_hess hn,smul_add Complex.I,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
  congr 1
  abel

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
