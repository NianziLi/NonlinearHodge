import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveTensors

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]


abbrev Chart (X : Type*) [TopologicalSpace X] := OpenPartialHomeomorph X ℂ

def Regular (e : Chart X) : Prop :=
  ∀ y ∈ e.source, AnalyticAt ℂ (chartAt ℂ y ∘ e.symm) (e y) ∧
    AnalyticAt ℂ (e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)

theorem regChart (h : ComplexAtlas X) (i : X) : Regular (chartAt ℂ i) :=
  fun y hy => ⟨h i y y hy (mem_chart_source ℂ y),h y i y (mem_chart_source ℂ y) hy⟩

theorem Regular.transition {e d : Chart X} (he : Regular e) (hd : Regular d)
    {x : X} (hx : x ∈ e.source) (hy : x ∈ d.source) :
    AnalyticAt ℂ (d ∘ e.symm) (e x) :=
  analytic_trans (mem_chart_source ℂ x) hx (hd x hy).2 (he x hx).1

def component (e : Chart X) (q : ℕ) (f : X → ℂ) (z : ℂ) :=
  let y := e.symm z
  (jac e (chartAt ℂ y) y ^ (-1 : ℤ) * star (jac e (chartAt ℂ y) y) ^ q) * f y

theorem component_eq (i : X) (q : ℕ) (f : X → ℂ) :
    component (chartAt ℂ i) q f = coeff (-1) q f i := by
  funext z
  simp only [component,coeff,change,zpow_natCast]

theorem factor_ne {e : Chart X} (he : Regular e) {x : X} (hx : x ∈ e.source) :
    jac e (chartAt ℂ x) x ≠ 0 := right_ne_zero_of_mul_eq_one
  (jac_inv hx (mem_chart_source ℂ x) (he x hx).1 (he x hx).2)

theorem component_at {e : Chart X} {x : X} (hx : x ∈ e.source) (q : ℕ) (f : X → ℂ) :
    component e q f (e x) =
      (jac e (chartAt ℂ x) x ^ (-1 : ℤ) * star (jac e (chartAt ℂ x) x) ^ q) * f x := by
  simp only [component,e.left_inv hx]

theorem component_move {e d : Chart X} (he : Regular e) (hd : Regular d)
    {x : X} (hx : x ∈ e.source) (hy : x ∈ d.source) (q : ℕ) (f : X → ℂ) :
    component e q f (e x) =
      (jac d e x * star (jac e d x) ^ q) * component d q f (d x) := by
  have hi := jac_inv hx hy (he.transition hd hx hy) (hd.transition he hy hx)
  have hu := jac_chain hx hy (he.transition hd hx hy) (hd x hy).1
  rw [component_at hx,component_at hy,← hu,mul_zpow,star_mul,mul_pow,
    zpow_neg_one (jac e d x),← eq_inv_of_mul_eq_one_left hi]
  ring

theorem component_germ {e d : Chart X} (he : Regular e) (hd : Regular d)
    {x : X} (hx : x ∈ e.source) (hy : x ∈ d.source) (q : ℕ) (f : X → ℂ) :
    let w := d ∘ e.symm
    let v := e ∘ d.symm
    component e q f =ᶠ[𝓝 (e x)] fun t =>
      (deriv v (w t) * star (deriv w t) ^ q) * component d q f (w t) := by
  have ho : d.source ∈ 𝓝 (e.symm (e x)) := by rw [e.left_inv hx]; exact d.open_source.mem_nhds hy
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds ho] with z hz hz'
  have ht := component_move he hd (e.map_target hz) hz' q f
  unfold jac at ht
  rw [e.right_inv hz] at ht
  exact ht

theorem component_smooth {e d : Chart X} (he : Regular e) (hd : Regular d)
    {x : X} (hx : x ∈ e.source) (hy : x ∈ d.source) {q : ℕ} {f : X → ℂ}
    (hf : ContDiffAt ℝ ∞ (component d q f) (d x)) :
    ContDiffAt ℝ ∞ (component e q f) (e x) := by
  have ha := he.transition hd hx hy
  have hb := (hd.transition he hy hx).deriv
  have hu : (d ∘ e.symm) (e x) = d x := congrArg d (e.left_inv hx)
  rw [← hu] at hf hb
  have h1 : ContDiffAt ℝ ∞ (fun t => star (deriv (d ∘ e.symm) t)) (e x) :=
    Complex.conjCLE.contDiff.contDiffAt.comp _ (ha.deriv.contDiffAt.restrict_scalars ℝ)
  have h2 : ContDiffAt ℝ ∞ (d ∘ e.symm) (e x) := ha.contDiffAt.restrict_scalars ℝ
  exact ((((hb.contDiffAt.restrict_scalars ℝ).comp _ h2).mul (h1.pow q)).mul
    (hf.comp _ h2)).congr_of_eventuallyEq (component_germ he hd hx hy q f)

theorem in_chart (h : ComplexAtlas X) {e : Chart X} (he : Regular e)
    {q : ℕ} (f : ↥(forms X (-1) q)) {x : X} (hx : x ∈ e.source) :
    ContDiffAt ℝ ∞ (component e q f.val) (e x) := by
  have hy := mem_chart_source ℂ x
  apply component_smooth he (regChart h x) hx hy
  rw [component_eq]
  exact smooth _ _ f x x hy

theorem in_chart_deriv (h : ComplexAtlas X) {e : Chart X} (he : Regular e)
    (f : ↥(forms X (-1) 0)) {x : X} (hx : x ∈ e.source) :
    dbar (component e 0 f.val) (e x) 1 = component e 1 (delta h (-1) f).val (e x) := by
  let d := chartAt ℂ x
  have hd := regChart h x
  have hy := mem_chart_source ℂ x
  have ha := he.transition hd hx hy
  have hb := (hd.transition he hy hx).deriv
  have hu : (d ∘ e.symm) (e x) = d x := congrArg d (e.left_inv hx)
  have hf : ContDiffAt ℝ ∞ (component d 0 f.val) (d x) :=
    in_chart h hd (q := 0) f hy
  rw [← hu] at hf hb
  have ht := component_germ he hd hx hy 0 f.val
  simp only [pow_zero,mul_one] at ht
  rw [dbar_congr_germ ht,dbar_transport (g := fun t => deriv (e ∘ (chartAt ℂ x).symm) ((chartAt ℂ x ∘ e.symm) t))
    (w := chartAt ℂ x ∘ e.symm) (f := component (chartAt ℂ x) 0 f.val) (hb.comp ha).differentiableAt ha.differentiableAt
    (hf.differentiableAt (by simp)),component_move he hd hx hy]
  simp only [Function.comp_apply,e.left_inv hx,component_eq,coeff_center,pow_one]
  rfl


end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
variable {ι : Type} [Fintype ι] (D : CurveDisks X ι)


omit [Fintype ι] in
theorem disk_regular (i : ι) : Regular (D.e i) :=
  fun y hy => ⟨(D.d i).inverse y hy,(D.d i).forward y hy⟩

def onDisks (q : ℕ) (f : X → ℂ) (x : X) :=
  component (D.e (D.index x)) q f (D.e (D.index x) x)

omit [Fintype ι] in
theorem onDisks_surj (q : ℕ) : Function.Surjective (onDisks D q) := by
  intro a
  let c := fun x => jac (D.e (D.index x)) (chartAt ℂ x) x
  refine ⟨fun x => a x / (c x ^ (-1:ℤ) * star (c x) ^ q),?_⟩
  funext x
  have hx : x ∈ (D.e (D.index x)).source := (D.center x).1
  have hc : c x ≠ 0 := factor_ne (disk_regular D _) hx
  rw [onDisks,component_at hx]
  exact mul_div_cancel₀ _ (mul_ne_zero (zpow_ne_zero _ hc) (pow_ne_zero _ (star_ne_zero.mpr hc)))

omit [Fintype ι] in
theorem onDisks_inj (q : ℕ) : Function.Injective (onDisks D q) := by
  intro a b e
  funext x
  have hx : x ∈ (D.e (D.index x)).source := (D.center x).1
  have hc := factor_ne (disk_regular D _) hx
  have ht := congrFun e x
  rw [onDisks,onDisks,component_at hx,component_at hx] at ht
  exact mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero _ hc) (pow_ne_zero _ (star_ne_zero.mpr hc))) ht

omit [Fintype ι] in
theorem onDisks_at {i : ι} {z : ℂ} (hz : z ∈ (D.e i).target) (f : X → ℂ) :
    D.localForm (onDisks D 1 f) i z = component (D.e i) 1 f z := by
  have ht := component_move (disk_regular D i) (disk_regular D _) ((D.e i).map_target hz)
    (D.center ((D.e i).symm z)).1 1 f
  rw [(D.e i).right_inv hz,pow_one] at ht
  exact ht.symm

omit [Fintype ι] in
theorem smooth_of_disk (h : ComplexAtlas X) {q : ℕ} {f : X → ℂ}
    (hf : ∀ i z, z ∈ ball (0:ℂ) 1 → ContDiffAt ℝ ∞ (component (D.e i) q f) z) :
    f ∈ forms X (-1) q := by
  intro j x hx
  rw [← component_eq]
  exact component_smooth (regChart h j) (disk_regular D (D.index x)) hx
    (D.larger x).1 (hf _ _ (D.larger x).2)

omit [Fintype ι] in
theorem disk_smooth (h : ComplexAtlas X) (q : ℕ) (f : ↥(forms X (-1) q))
    (i : ι) {z : ℂ} (hz : z ∈ (D.e i).target) :
    ContDiffAt ℝ ∞ (component (D.e i) q f.val) z := by
  have ht := in_chart h (disk_regular D i) (q := q) f ((D.e i).map_target hz)
  rwa [(D.e i).right_inv hz] at ht

def diskForm (h : ComplexAtlas X) (f : ↥(forms X (-1) 1)) : ↥D.forms :=
  ⟨onDisks D 1 f.val, by
    intro i z hz
    have ht := D.domain i (ball_subset_closedBall hz)
    apply (disk_smooth D h 1 f i ht).congr_of_eventuallyEq
    filter_upwards [(D.e i).open_target.mem_nhds ht] with t ht'
    exact onDisks_at D ht' f.val⟩

omit [Fintype ι] in
theorem diskForm_surj (h : ComplexAtlas X) : Function.Surjective (diskForm D h) := by
  intro a
  obtain ⟨f,hf⟩ := onDisks_surj D 1 a.val
  have hm : f ∈ forms X (-1) 1 := by
    apply smooth_of_disk D h (q := 1)
    intro i z hz
    have ht := D.domain i (ball_subset_closedBall hz)
    apply (a.property i z hz).congr_of_eventuallyEq
    filter_upwards [(D.e i).open_target.mem_nhds ht] with t ht'
    exact (onDisks_at D ht' f).symm.trans (congrArg (fun v => D.localForm v i t) hf)
  exact ⟨⟨f,hm⟩,Subtype.ext hf⟩

variable [T2Space X]

def classOf (h : ComplexAtlas X) : ↥(forms X (-1) 1) →ₗ[ℂ] D.tangentAtlas.H1 where
  toFun f := D.classMap (diskForm D h f)
  map_add' f g := by
    rw [← map_add]
    apply congrArg D.classMap
    apply Subtype.ext
    funext x
    simp [diskForm,onDisks,component,mul_add]
  map_smul' c f := by
    let a := diskForm D h (c • f)
    let b := diskForm D h f
    have hv (i : ι) : D.potential a i = c • D.potential b i := by
      have ht : D.data a i = c • D.data b i := by
        apply ContinuousMap.ext
        intro z
        change D.localForm a.val i z = c • D.localForm b.val i z
        simp [a,b,diskForm,onDisks,component,CurveDisks.localForm,mul_left_comm,mul_assoc]
      unfold CurveDisks.potential
      rw [ht,map_smul]
    change D.project (D.cocycle (D.potential_is_primitive a)) =
      c • D.project (D.cocycle (D.potential_is_primitive b))
    rw [← map_smul]
    apply congrArg D.project
    apply Subtype.ext
    funext p
    rcases p with ⟨i,j⟩
    apply ContinuousMap.ext
    intro z
    let t := D.tangentAtlas
    change D.potential a i (t.source i j z) -
      t.factor i j z * D.potential a j (t.target i j z) = c •
      (D.potential b i (t.source i j z) - t.factor i j z * D.potential b j (t.target i j z))
    simp only [hv,ContinuousMap.smul_apply,smul_eq_mul]
    ring

theorem classOf_surj (h : ComplexAtlas X) : Function.Surjective (classOf D h) :=
  D.classMap_surjective.comp (diskForm_surj D h)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
