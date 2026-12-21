import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveDolbeaultClasses

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

def jac (e d : OpenPartialHomeomorph X ℂ) (x : X) : ℂ :=
  deriv (d ∘ e.symm) (e x)

omit [ChartedSpace ℂ X] in
theorem jac_self {e : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ e.source) :
    jac e e x = 1 := by
  have ht : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    exact e.right_inv hz
  exact ht.deriv_eq.trans (deriv_id _)

omit [ChartedSpace ℂ X] in
theorem jac_chain {e d b : OpenPartialHomeomorph X ℂ} {x : X}
    (he : x ∈ e.source) (hd : x ∈ d.source)
    (ha : AnalyticAt ℂ (d ∘ e.symm) (e x))
    (hb : AnalyticAt ℂ (b ∘ d.symm) (d x)) :
    jac d b x * jac e d x = jac e b x := by
  have hi : (d ∘ e.symm) (e x) = d x := congrArg d (e.left_inv he)
  have ht : (b ∘ d.symm) ∘ (d ∘ e.symm) =ᶠ[𝓝 (e x)] b ∘ e.symm := by
    have ho : d.source ∈ 𝓝 (e.symm (e x)) := by rw [e.left_inv he]; exact d.open_source.mem_nhds hd
    filter_upwards [(e.continuousAt_symm (e.map_source he)).preimage_mem_nhds ho] with z hz
    exact congrArg b (d.left_inv hz)
  have hh := ht.deriv_eq
  rw [deriv_comp _ (show DifferentiableAt ℂ (b ∘ d.symm) ((d ∘ e.symm) (e x)) from
    by rw [hi]; exact hb.differentiableAt) ha.differentiableAt,hi] at hh
  exact hh

omit [ChartedSpace ℂ X] in
theorem jac_inv {e d : OpenPartialHomeomorph X ℂ} {x : X}
    (he : x ∈ e.source) (hd : x ∈ d.source)
    (ha : AnalyticAt ℂ (d ∘ e.symm) (e x))
    (hb : AnalyticAt ℂ (e ∘ d.symm) (d x)) :
    jac d e x * jac e d x = 1 :=
  (jac_chain he hd ha hb).trans (jac_self he)

def change (i x : X) := jac (chartAt ℂ i) (chartAt ℂ x) x

@[simp] theorem change_self (x : X) : change x x = 1 :=
  jac_self (mem_chart_source ℂ x)

theorem change_ne (h : ComplexAtlas X) {i x : X} (hx : x ∈ (chartAt ℂ i).source) :
    change i x ≠ 0 := by
  have hy := mem_chart_source ℂ x
  exact right_ne_zero_of_mul_eq_one (jac_inv hx hy (h i x x hx hy) (h x i x hy hx))

/-- Components stored pointwise in the preferred chart, expressed in chart i. -/
def coeff (p q : ℤ) (f : X → ℂ) (i : X) (z : ℂ) :=
  let x := (chartAt ℂ i).symm z
  (change i x ^ p * star (change i x) ^ q) * f x

theorem coeff_at (p q : ℤ) (f : X → ℂ) {i x : X} (hx : x ∈ (chartAt ℂ i).source) :
    coeff p q f i (chartAt ℂ i x) = (change i x ^ p * star (change i x) ^ q) * f x := by
  simp only [coeff,(chartAt ℂ i).left_inv hx]

@[simp] theorem coeff_center (p q : ℤ) (f : X → ℂ) (x : X) :
    coeff p q f x (chartAt ℂ x x) = f x := by
  simp [coeff_at _ _ _ (mem_chart_source ℂ x)]

theorem coeff_add (p q : ℤ) (f g : X → ℂ) (i : X) :
    coeff p q (f+g) i = fun z => coeff p q f i z + coeff p q g i z := by
  funext; simp [coeff,mul_add]

theorem coeff_smul (p q : ℤ) (c : ℂ) (f : X → ℂ) (i : X) :
    coeff p q (c • f) i = fun z => c • coeff p q f i z := by
  funext; simp [coeff,mul_left_comm]

def forms (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (p q : ℤ) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ i x, x ∈ (chartAt ℂ i).source →
    ContDiffAt ℝ ∞ (coeff p q f i) (chartAt ℂ i x)}
  zero_mem' := by
    intro i x _
    rw [show coeff p q (0 : X → ℂ) i = fun _ => 0 from by funext; simp [coeff]]
    exact contDiffAt_const
  add_mem' := by
    intro f g hf hg i x hx
    rw [coeff_add]
    exact (hf i x hx).add (hg i x hx)
  smul_mem' := by
    intro c f hf i x hx
    rw [coeff_smul]
    exact (contDiffAt_const (c := c)).smul (hf i x hx)

theorem smooth (p q : ℤ) (f : ↥(forms X p q)) (i x : X) (hx : x ∈ (chartAt ℂ i).source) :
    ContDiffAt ℝ ∞ (coeff p q f.val i) (chartAt ℂ i x) := f.property i x hx

theorem coeff_transfer (h : ComplexAtlas X) (p : ℤ) (f : X → ℂ) {i j x : X}
    (hi : x ∈ (chartAt ℂ i).source) (hj : x ∈ (chartAt ℂ j).source) :
    let w := (chartAt ℂ j) ∘ (chartAt ℂ i).symm
    coeff p 0 f i =ᶠ[𝓝 (chartAt ℂ i x)] fun t => deriv w t ^ p * coeff p 0 f j (w t) := by
  let e := chartAt ℂ i
  let d := chartAt ℂ j
  have ho : d.source ∈ 𝓝 (e.symm (e x)) := by rw [e.left_inv hi]; exact d.open_source.mem_nhds hj
  filter_upwards [e.open_target.mem_nhds (e.map_source hi),
    (e.continuousAt_symm (e.map_source hi)).preimage_mem_nhds ho] with z hz hz'
  let y := e.symm z
  have h1 : y ∈ e.source := e.map_target hz
  have h2 : y ∈ d.source := hz'
  have h3 := mem_chart_source ℂ y
  have eq : change j y * deriv (d ∘ e.symm) z = change i y := by
    have ht := jac_chain h1 h2 (h i j y h1 h2) (h j y y h2 h3)
    change change j y * deriv (d ∘ e.symm) (e (e.symm z)) = change i y at ht
    rwa [e.right_inv hz] at ht
  change (change i y ^ p * star (change i y) ^ (0:ℤ)) * f y =
    deriv (d ∘ e.symm) z ^ p * coeff p 0 f j (chartAt ℂ j y)
  rw [coeff_at _ _ _ h2,← eq,mul_zpow]
  simp only [zpow_zero,mul_one]
  ring

def raw (p : ℤ) (f : X → ℂ) (x : X) := dbar (coeff p 0 f x) (chartAt ℂ x x) 1

theorem raw_at (h : ComplexAtlas X) (p : ℤ) (f : ↥(forms X p 0)) (i x : X)
    (hx : x ∈ (chartAt ℂ i).source) :
    dbar (coeff p 0 f.val i) (chartAt ℂ i x) 1 =
      coeff p 1 (raw p f.val) i (chartAt ℂ i x) := by
  have hy := mem_chart_source ℂ x
  let w := chartAt ℂ x ∘ (chartAt ℂ i).symm
  have hw : AnalyticAt ℂ w (chartAt ℂ i x) := h i x x hx hy
  have hv : AnalyticAt ℂ (fun z => deriv w z ^ p) (chartAt ℂ i x) :=
    hw.deriv.zpow (change_ne h hx)
  have he : w (chartAt ℂ i x) = chartAt ℂ x x := congrArg (chartAt ℂ x) ((chartAt ℂ i).left_inv hx)
  have hf : DifferentiableAt ℝ (coeff p 0 f.val x) (w (chartAt ℂ i x)) := by
    rw [he]
    exact (smooth p 0 f x x hy).differentiableAt (by simp)
  rw [dbar_congr_germ (coeff_transfer h p f.val hx hy),
    dbar_transport hv.differentiableAt hw.differentiableAt hf,he,coeff_at _ _ _ hx,zpow_one]
  rfl

def delta (h : ComplexAtlas X) (p : ℤ) : ↥(forms X p 0) →ₗ[ℂ] ↥(forms X p 1) where
  toFun f := ⟨raw p f.val, by
    intro i x hx
    let e := chartAt ℂ i
    have hd := (smooth p 0 f i x hx).fderiv_right (m := ∞) (by simp)
    have ht : ContDiffAt ℝ ∞ (fun t => dbar (coeff p 0 f.val i) t 1) (e x) := by
      simp only [dbar,antiPart_apply,smul_eq_mul]
      exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
        (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))
    apply ht.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with t ht'
    have hy := raw_at h p f i (e.symm t) (e.map_target ht')
    change dbar _ (e (e.symm t)) 1 = coeff _ _ _ _ (e (e.symm t)) at hy
    rwa [e.right_inv ht',eq_comm] at hy⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    have hf := (smooth p 0 f x x (mem_chart_source ℂ x)).differentiableAt (by simp)
    have hg := (smooth p 0 g x x (mem_chart_source ℂ x)).differentiableAt (by simp)
    change raw p (f.val + g.val) x = raw p f.val x + raw p g.val x
    simp only [raw,coeff_add,dbar,fderiv_fun_add hf hg,antiPart_apply,
      add_apply,smul_eq_mul]
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext x
    have hf := (smooth p 0 f x x (mem_chart_source ℂ x)).differentiableAt (by simp)
    change raw p (c • f.val) x = c • raw p f.val x
    simp only [raw,coeff_smul,dbar,fderiv_fun_const_smul hf c,antiPart_apply,
      smul_apply]
    simp only [smul_eq_mul]
    ring

theorem delta_at (h : ComplexAtlas X) (p : ℤ) (f : ↥(forms X p 0)) (i x : X)
    (hx : x ∈ (chartAt ℂ i).source) :
    dbar (coeff p 0 f.val i) (chartAt ℂ i x) 1 =
      coeff p 1 (delta h p f).val i (chartAt ℂ i x) :=
  raw_at h p f i x hx

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
