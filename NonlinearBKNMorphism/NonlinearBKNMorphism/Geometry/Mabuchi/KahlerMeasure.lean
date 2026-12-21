import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! Li–Sheng, Proposition 5.27. We use the Riemannian density of a
Kähler form in real coordinates. Its value is the square root of the
absolute determinant of the alternating matrix, since multiplication
by the complex structure has real determinant one. This is the volume
of the Kähler metric. The change-of-variables argument also proves
local finiteness and full support of the resulting measure. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold Matrix
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

variable {n : ℕ}

def realFrame (n : ℕ) : RealCoord n ≃L[ℝ] Coord n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := complexify
      invFun := fun z j => if j.2 = true then (z j.1).im else (z j.1).re
      left_inv := by
        intro x
        funext j
        rcases j with ⟨j,b⟩
        cases b <;> simp [complexify]
      right_inv := by
        intro z
        funext i
        apply Complex.ext <;> simp [complexify]
      map_add' := by
        intro x y
        funext i
        apply Complex.ext <;> simp [complexify]
      map_smul' := by
        intro r x
        funext i
        apply Complex.ext <;> simp [complexify] }

def formMatrix (A : Bilinear n) : Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  Matrix.of fun i j => A (realFrame n (Pi.basisFun ℝ (Fin n × Bool) i))
    (realFrame n (Pi.basisFun ℝ (Fin n × Bool) j))

def density (A : Bilinear n) : ℝ := Real.sqrt |(formMatrix A).det|

lemma density_continuous (n : ℕ) : Continuous (density (n := n)) := by
  have h : Continuous (fun A : Bilinear n => formMatrix A) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact h.matrix_det.abs.sqrt

lemma density_pos (A : Bilinear n)
    (hpos : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v)) : 0 < density A := by
  let b := Pi.basisFun ℝ (Fin n × Bool)
  let e := realFrame n
  let T : Module.End ℝ (RealCoord n) :=
    { toFun := fun x i => A (e x) (e (b i))
      map_add' := by
        intro x y
        funext i
        simp only [map_add,ContinuousLinearMap.add_apply,Pi.add_apply]
      map_smul' := by
        intro r x
        funext i
        simp only [map_smul,ContinuousLinearMap.smul_apply,Pi.smul_apply,RingHom.id_apply] }
  have hzero (x : RealCoord n) (hx : T x = 0) : x = 0 := by
    have hi (i : Fin n × Bool) : A (e x) (e (b i)) = 0 := congrFun hx i
    have ha (v : RealCoord n) : A (e x) (e v) = 0 := by
      rw [← b.sum_repr v]
      simp only [map_sum,map_smul,hi,smul_zero,Finset.sum_const_zero]
    by_contra hn
    have hne : e x ≠ 0 := fun h => hn (e.injective (h.trans (map_zero e).symm))
    have h := ha (e.symm (Complex.I • e x))
    rw [e.apply_symm_apply] at h
    exact (ne_of_gt (hpos _ hne)) h
  have inj : Function.Injective T := by
    intro x y h
    exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub,h,sub_self]))
  let L := LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  have hleft : L.symm.toLinearMap.comp T = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hd : LinearMap.det T ≠ 0 := by
    intro hz
    have h := congrArg LinearMap.det hleft
    rw [LinearMap.det_comp,LinearMap.det_id,hz,mul_zero] at h
    exact zero_ne_one h
  have hm : formMatrix A = (LinearMap.toMatrix b b T)ᵀ := by
    ext i j
    simp [formMatrix,LinearMap.toMatrix_apply,b,T,e]
  unfold density
  rw [hm,Matrix.det_transpose,LinearMap.det_toMatrix]
  exact Real.sqrt_pos.mpr (abs_pos.mpr hd)

lemma density_change (A B : Bilinear n) (L : RealCoord n →L[ℝ] RealCoord n)
    (h : ∀ u v, A (realFrame n u) (realFrame n v) =
      B (realFrame n (L u)) (realFrame n (L v))) :
    density A = |LinearMap.det L.toLinearMap| * density B := by
  let b := Pi.basisFun ℝ (Fin n × Bool)
  let e := realFrame n
  let M := LinearMap.toMatrix b b L.toLinearMap
  have expand (i : Fin n × Bool) : e (L (b i)) = ∑ j, M j i • e (b j) := by
    have he := congrArg (fun v => e v) (b.sum_repr (L (b i)))
    simp only [map_sum,map_smul] at he
    simp only [M,LinearMap.toMatrix_apply]
    exact he.symm
  have hm : formMatrix A = Mᵀ * (formMatrix B * M) := by
    ext i j
    change A (e (b i)) (e (b j)) = _
    rw [h,expand i,map_sum,ContinuousLinearMap.sum_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul,ContinuousLinearMap.smul_apply,Matrix.transpose_apply]
    change M k i * B (e (b k)) (e (L (b j))) = M k i * (formMatrix B * M) k j
    apply congrArg (fun x : ℝ => M k i * x)
    rw [expand j,map_sum,Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [map_smul,smul_eq_mul]
    exact mul_comm _ _
  have md : M.det = LinearMap.det L.toLinearMap := LinearMap.det_toMatrix _ _
  unfold density
  rw [hm,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,md]
  have he (x y : ℝ) : |x * (y*x)| = |x|^2 * |y| := by
    rw [abs_mul,abs_mul]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

lemma local_facts {ω : Forms n Y} (h : Kahler ω) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) :
    (∀ a, ω c z a a = 0) ∧
    (∀ a b, ω c z (Complex.I • a) (Complex.I • b) = ω c z a b) ∧
    (∀ a, a ≠ 0 → 0 < ω c z a (Complex.I • a)) ∧
    ∀ a b d, fderiv ℝ (ω c) z a b d + fderiv ℝ (ω c) z b d a +
      fderiv ℝ (ω c) z d a b = 0 := by
  exact (h.1 c).2.2 z hz

def recover (c : Patch n Y) : Y → Coord n := Classical.choose c.inverse

lemma recover_spec (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    recover c (c.param z) = z ∧
    MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (recover c) (c.param z) :=
  Classical.choose_spec c.inverse z hz

lemma recover_image (c : Patch n Y) {y : Y} (hy : y ∈ c.param '' c.dom) :
    recover c y ∈ c.dom ∧ c.param (recover c y) = y ∧
    MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (recover c) y := by
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨by rw [(recover_spec c z hz).1]; exact hz,
    congrArg c.param (recover_spec c z hz).1,(recover_spec c z hz).2⟩

lemma transition (c d : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (h : c.param z ∈ d.param '' d.dom) :
    recover d (c.param z) ∈ d.dom ∧ DifferentiableAt ℂ (recover d ∘ c.param) z ∧
    ∀ᶠ w in 𝓝 z, c.param w = d.param ((recover d ∘ c.param) w) := by
  have hr := recover_image d h
  have hm := hr.2.2.comp z (c.hol z hz)
  have hd : DifferentiableAt ℂ (recover d ∘ c.param) z := by
    first
    | simpa using hm
    | apply hm.2.differentiableAt
      have hfull : Set.range 𝓘(ℂ, Coord n) = Set.univ := by
        ext x
        exact ⟨fun _ => Set.mem_univ _,fun _ => ⟨x,rfl⟩⟩
      simp [hfull]
  refine ⟨hr.1,hd,?_⟩
  filter_upwards [(c.hol z hz).continuousAt (d.openImage.mem_nhds h)] with w hw
  exact (recover_image d hw).2.1.symm

variable [BorelSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]

open scoped ContDiff in
lemma covered (y : Y) : ∃ (c : Patch n Y) (x : RealCoord n),
    realFrame n x ∈ c.dom ∧ c.param (realFrame n x) = y := by
  classical
  let e := chartAt (Coord n) y
  let p : Coord n → Y := fun z => if z ∈ e.target then e.symm z else y
  have hp (z : Coord n) (hz : z ∈ e.target) : p z = e.symm z := if_pos hz
  have hi : p '' e.target = e.source := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hp z hz]
      exact e.symm.map_source hz
    · intro hw
      exact ⟨e w,e.map_source hw,(hp _ (e.map_source hw)).trans (e.left_inv hw)⟩
  have hm : Measurable p := by
    apply measurable_of_isOpen
    intro s hs
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' s) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact inter_mem (e.open_target.mem_nhds hz.1)
        (e.symm.continuousAt hz.1 (hs.mem_nhds hz.2))
    have hset : p ⁻¹' s = (e.target ∩ e.symm ⁻¹' s) ∪
        (e.targetᶜ ∩ (fun _ : Coord n => y) ⁻¹' s) := by
      ext z
      by_cases hz : z ∈ e.target <;> simp [p,hz]
    rw [hset]
    exact ho.measurableSet.union
      (e.open_target.measurableSet.compl.inter (measurable_const hs.measurableSet))
  let c : Patch n Y :=
    { dom := e.target
      param := p
      openDom := e.open_target
      openImage := by rw [hi]; exact e.open_source
      meas := hm.comp (show Measurable (@complexify n) from (realFrame n).continuous.measurable)
      hol := by
        intro z hz
        have hd : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e.symm z := by
          have hs : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e.symm e.target := by
            apply contMDiffOn_chart_symm
          exact (hs.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [e.open_target.mem_nhds hz] with w hw
        exact hp w hw
      inverse := by
        refine ⟨e,?_⟩
        intro z hz
        rw [hp z hz]
        refine ⟨e.right_inv hz,?_⟩
        have hs : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e e.source := by
          apply contMDiffOn_chart
        exact (hs.contMDiffAt (e.open_source.mem_nhds (e.symm.map_source hz))).mdifferentiableAt
          (by simp) }
  have hy : y ∈ e.source := mem_chart_source _ _
  refine ⟨c,(realFrame n).symm (e y),?_,?_⟩
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact e.map_source hy
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (hp _ (e.map_source hy)).trans (e.left_inv hy)

def chartMass (ω : Forms n Y) (c : Patch n Y) : Measure Y :=
  Measure.map (c.param ∘ realFrame n)
    (((volume : Measure (RealCoord n)).restrict ((realFrame n) ⁻¹' c.dom)).withDensity
      (fun x => ENNReal.ofReal (density (ω c (realFrame n x)))))

def volumeOf (ω : Forms n Y) : Measure Y := sSup (Set.range (chartMass ω))

def parameterSet (c : Patch n Y) (s : Set Y) : Set (RealCoord n) :=
  (c.param ∘ realFrame n) ⁻¹' s ∩ (realFrame n) ⁻¹' c.dom

lemma parameters_measurable (c : Patch n Y) {s : Set Y} (hs : MeasurableSet s) :
    MeasurableSet (parameterSet c s) :=
  (c.meas hs).inter ((realFrame n).continuous.measurable c.openDom.measurableSet)

lemma chartMass_apply (ω : Forms n Y) (c : Patch n Y) {s : Set Y}
    (hs : MeasurableSet s) : chartMass ω c s =
      ∫⁻ x in parameterSet c s, ENNReal.ofReal (density (ω c (realFrame n x))) := by
  have hm : Measurable (c.param ∘ realFrame n) := c.meas
  rw [chartMass,parameterSet,Measure.map_apply hm hs,withDensity_apply _ (hm hs),
    Measure.restrict_restrict (hm hs)]

lemma chartMass_le (ω : Forms n Y) (c : Patch n Y) : chartMass ω c ≤ volumeOf ω :=
  le_sSup ⟨c,rfl⟩

lemma chartMass_compare {ω : Forms n Y} (hω : Kahler ω) (c d : Patch n Y)
    {s : Set Y} (hs : MeasurableSet s) (hsd : s ⊆ d.param '' d.dom) :
    chartMass ω c s ≤ chartMass ω d s := by
  let e := realFrame n
  let g := recover d ∘ c.param
  let T := fun x : RealCoord n => e.symm (g (e x))
  let L := fun x : RealCoord n => e.symm.toContinuousLinearMap.comp
    ((fderiv ℝ g (e x)).comp e.toContinuousLinearMap)
  let S := parameterSet c s
  have hS : MeasurableSet S := parameters_measurable c hs
  have info (x : RealCoord n) (hx : x ∈ S) :
      g (e x) ∈ d.dom ∧ DifferentiableAt ℂ g (e x) ∧
      ∀ᶠ w in 𝓝 (e x), c.param w = d.param (g w) :=
    transition c d (e x) hx.2 (hsd hx.1)
  have ht (x : RealCoord n) : e (T x) = g (e x) := e.apply_symm_apply _
  have he (x : RealCoord n) (hx : x ∈ S) : c.param (e x) = d.param (e (T x)) := by
    rw [ht]
    exact (info x hx).2.2.self_of_nhds
  have hinj : Set.InjOn T S := by
    intro x hx y hy hxy
    have hp : c.param (e x) = c.param (e y) := by rw [he x hx,he y hy,hxy]
    apply e.injective
    rw [← (recover_spec c (e x) hx.2).1,← (recover_spec c (e y) hy.2).1,hp]
  have hsub : T '' S ⊆ parameterSet d s := by
    rintro _ ⟨x,hx,rfl⟩
    change d.param (e (T x)) ∈ s ∧ e (T x) ∈ d.dom
    rw [← he x hx,ht]
    exact ⟨hx.1,(info x hx).1⟩
  have hd : ∀ x ∈ S, HasFDerivWithinAt T (L x) S x := by
    intro x hx
    have hg := ((info x hx).2.1.hasFDerivAt.restrictScalars ℝ).differentiableAt
    exact (e.symm.toContinuousLinearMap.hasFDerivAt.comp x
      (hg.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt)).hasFDerivWithinAt
  rw [chartMass_apply ω c hs,chartMass_apply ω d hs]
  calc
    _ = ∫⁻ x in T '' S, ENNReal.ofReal (density (ω d (e x))) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (volume : Measure (RealCoord n)) hS hd hinj]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      have h := info x hx
      have hform := hω.2 c d (e x) g hx.2 h.1 h.2.1 h.2.2
      have hden : density (ω c (e x)) =
          |LinearMap.det (L x).toLinearMap| * density (ω d (e (T x))) := by
        apply density_change
        intro u v
        rw [ht]
        change ω c (e x) (e u) (e v) =
          ω d (g (e x)) (e (e.symm (fderiv ℝ g (e x) (e u))))
            (e (e.symm (fderiv ℝ g (e x) (e v))))
        rw [e.apply_symm_apply,e.apply_symm_apply]
        exact hform (e u) (e v)
      refine (congrArg ENNReal.ofReal hden).trans ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _)] <;> rfl
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

lemma volume_local {ω : Forms n Y} (hω : Kahler ω) (d : Patch n Y)
    {s : Set Y} (hs : MeasurableSet s) (hsd : s ⊆ d.param '' d.dom) :
    volumeOf ω s = chartMass ω d s := by
  let U := d.param '' d.dom
  have hu : MeasurableSet U := d.openImage.measurableSet
  have hle : volumeOf ω ≤ chartMass ω d + (volumeOf ω).restrict Uᶜ := by
    refine sSup_le ?_
    rintro μ ⟨c,rfl⟩
    apply Measure.le_iff.mpr
    intro t ht
    rw [Measure.add_apply,Measure.restrict_apply ht]
    calc
      _ ≤ chartMass ω c ((t ∩ U) ∪ (t ∩ Uᶜ)) := by
        apply measure_mono
        intro x hx
        by_cases h : x ∈ U
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr ⟨hx,h⟩
      _ ≤ chartMass ω c (t ∩ U) + chartMass ω c (t ∩ Uᶜ) := measure_union_le _ _
      _ ≤ _ := add_le_add
        ((chartMass_compare hω c d (ht.inter hu) inter_subset_right).trans
          (measure_mono inter_subset_left))
        (Measure.le_iff.mp (chartMass_le ω c) _ (ht.inter hu.compl))
  have hempty : s ∩ Uᶜ = ∅ := by
    ext y
    exact ⟨fun hy => (hy.2 (hsd hy.1)).elim,fun hy => hy.elim⟩
  have h := Measure.le_iff.mp hle s hs
  rw [Measure.add_apply,Measure.restrict_apply hs,hempty,measure_empty,add_zero] at h
  exact le_antisymm h (Measure.le_iff.mp (chartMass_le ω d) s hs)

lemma density_at {ω : Forms n Y} (hω : Kahler ω) (c : Patch n Y)
    {x : RealCoord n} (hx : realFrame n x ∈ c.dom) :
    ContinuousAt (fun y => density (ω c (realFrame n y))) x :=
  (density_continuous n).continuousAt.comp
    (((hω.1 c).1.continuousOn.continuousAt (c.openDom.mem_nhds hx)).comp
      (realFrame n).continuous.continuousAt)

lemma volume_positive {ω : Forms n Y} (hω : Kahler ω) {s : Set Y}
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < volumeOf ω s := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨c,x,hx,hxy⟩ := covered (n := n) y
  let f := fun z => density (ω c (realFrame n z))
  have hp : 0 < f x := density_pos _ (local_facts hω c _ hx).2.2.1
  have hc : ContinuousAt (c.param ∘ realFrame n) x :=
    (c.hol _ hx).continuousAt.comp (realFrame n).continuous.continuousAt
  have hmem : parameterSet c s ∈ 𝓝 x :=
    inter_mem (hc (hs.mem_nhds (by rw [Function.comp_apply,hxy]; exact hy)))
      ((realFrame n).continuous.continuousAt (c.openDom.mem_nhds hx))
  have hsmall : {z | f x / 2 < f z} ∈ 𝓝 x :=
    (density_at hω c hx) (Ioi_mem_nhds (half_lt_self hp))
  obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp (inter_mem hmem hsmall)
  refine lt_of_lt_of_le ?_ (Measure.le_iff.mp (chartMass_le ω c) s hs.measurableSet)
  rw [chartMass_apply ω c hs.measurableSet]
  calc
    0 < ENNReal.ofReal (f x / 2) * volume U :=
      pos_iff_ne_zero.mpr (mul_ne_zero
        (ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hp)))
        (ne_of_gt (ho.measure_pos volume ⟨x,hm⟩)))
    _ = ∫⁻ _ in U, ENNReal.ofReal (f x / 2) := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ z in U, ENNReal.ofReal (f z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hU hz).2)
    _ ≤ _ := by
      have hsub : U ⊆ parameterSet c s := fun _ hz => (hU hz).1
      exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

lemma finite_neighborhood {ω : Forms n Y} (hω : Kahler ω) (y : Y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ volumeOf ω U < ⊤ := by
  obtain ⟨c,x,hx,rfl⟩ := covered (n := n) y
  let e := realFrame n
  let f := fun z => density (ω c (e z))
  have h : {z | f z < f x + 1} ∈ 𝓝 x :=
    (density_at hω c hx) (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  let q := e.symm ∘ recover c
  have hq : ContinuousAt q (c.param (e x)) :=
    e.symm.continuous.continuousAt.comp (recover_spec c (e x) hx).2.continuousAt
  have hqx : q (c.param (e x)) = x := by
    rw [show q (c.param (e x)) = e.symm (recover c (c.param (e x))) from rfl,
      (recover_spec c _ hx).1,e.symm_apply_apply]
  have hq' : q ⁻¹' Metric.ball x r ∈ 𝓝 (c.param (e x)) :=
    hq (by rw [hqx]; exact Metric.ball_mem_nhds _ hr)
  obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (c.openImage.mem_nhds (show c.param (e x) ∈ c.param '' c.dom from
      ⟨e x,hx,rfl⟩)) hq')
  have hsub : parameterSet c U ⊆ Metric.ball x r := by
    intro z hz
    have h' : q (c.param (e z)) ∈ Metric.ball x r := (hU hz.1).2
    simpa only [q,Function.comp_apply,(recover_spec c (e z) hz.2).1,
      ContinuousLinearEquiv.symm_apply_apply] using h'
  refine ⟨U,ho,hm,?_⟩
  rw [volume_local hω c ho.measurableSet (fun _ hu => (hU hu).1),
    chartMass_apply ω c ho.measurableSet]
  calc
    _ ≤ ∫⁻ _ in parameterSet c U, ENNReal.ofReal (f x + 1) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (parameters_measurable c ho.measurableSet)] with z hz
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hb (hsub hz)))
    _ < ⊤ := by
      rw [lintegral_const,Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono (hsub.trans Metric.ball_subset_closedBall)).trans_lt
          (isCompact_closedBall x r).measure_lt_top)

lemma volume_finite [CompactSpace Y] {ω : Forms n Y} (hω : Kahler ω) :
    IsFiniteMeasure (volumeOf ω) := by
  letI : IsLocallyFiniteMeasure (volumeOf ω) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨U,ho,hy,hf⟩ := finite_neighborhood hω y
    exact ⟨U,ho.mem_nhds hy,hf⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

private lemma map_mono_homeo (f : Y ≃ₜ Y) {μ ν : Measure Y} (h : μ ≤ ν) :
    Measure.map f μ ≤ Measure.map f ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply f.continuous.measurable hs,Measure.map_apply f.continuous.measurable hs]
  exact Measure.le_iff.mp h _ (f.continuous.measurable hs)

private lemma chart_move (f : Bihol n Y) (ω : Forms n Y) (c : Patch n Y) :
    Measure.map f.e (chartMass (pull f ω) c) = chartMass ω (move f c) := by
  unfold chartMass
  exact Measure.map_map f.e.continuous.measurable
    (show Measurable (c.param ∘ realFrame n) from c.meas)

theorem volume_map (f : Bihol n Y) (ω : Forms n Y) :
    Measure.map f.e (volumeOf (pull f ω)) = volumeOf ω := by
  have undo (e : Y ≃ₜ Y) (μ : Measure Y) : Measure.map e.symm (Measure.map e μ) = μ := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    rw [show (e.symm : Y → Y) ∘ e = id from funext e.symm_apply_apply,Measure.map_id]
  have h : volumeOf (pull f ω) ≤ Measure.map f.e.symm (volumeOf ω) := by
    refine sSup_le ?_
    rintro μ ⟨c,rfl⟩
    have h' := map_mono_homeo f.e.symm (chartMass_le ω (move f c))
    rw [← chart_move,undo] at h'
    exact h'
  apply le_antisymm
  · have h' := map_mono_homeo f.e h
    exact h'.trans_eq (undo f.e.symm _)
  · refine sSup_le ?_
    rintro μ ⟨c,rfl⟩
    let g : Bihol n Y := ⟨f.e.symm,f.invHol,f.hol⟩
    have he : move f (move g c) = c := by
      refine Patch.ext rfl ?_
      funext z
      exact f.e.apply_symm_apply _
    have h' := map_mono_homeo f.e (chartMass_le (pull f ω) (move g c))
    rw [chart_move,he] at h'
    exact h'

lemma integral_move (f : Bihol n Y) (ω : Forms n Y) {u : Y → ℝ} (hu : Continuous u) :
    (∫ y, u (f.e y) ∂volumeOf (pull f ω)) = ∫ y, u y ∂volumeOf ω := by
  rw [← volume_map f ω]
  exact (integral_map f.e.continuous.measurable.aemeasurable hu.aestronglyMeasurable).symm

end ComplexFiberBundle.Geometry.Mabuchi.Orbit
end
