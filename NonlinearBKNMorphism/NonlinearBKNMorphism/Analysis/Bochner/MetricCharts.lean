import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume
import NonlinearBKNMorphism.Analysis.Integration.AtlasDensity

/-!

The two coordinate vectors used for the Gram determinant are the
actual tangent images under the inverse chart. Comparing these vectors
with the preferred chart trivializations identifies the resulting
measure with the existing metric volume, with its original factorial
and Haar normalizations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.MetricTensor
open Bundle Filter Set MeasureTheory TopologicalSpace DensityChart
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : MetricTensor B S) (b : Module.Basis ι ℝ B) (n : ℕ)

def chartInverse (c : OpenPartialHomeomorph S B) (s : S) : B →L[ℝ] B :=
  mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm (c s)

def chartGram (c : OpenPartialHomeomorph S B) (s : S) : LinearMap.BilinForm ℝ B :=
  (g.form s).comp (chartInverse c s).toLinearMap (chartInverse c s).toLinearMap

def chartDensity (c : OpenPartialHomeomorph S B) (s : S) : ℝ :=
  n.factorial * Real.sqrt |(LinearMap.BilinForm.toMatrix b (g.chartGram c s)).det|

theorem chartInverse_chartAt (p s : S) (hs : s ∈ (chartAt B p).source) :
    chartInverse (chartAt B p) s = (trivializationAt B (TangentSpace 𝓘(ℝ,B)) p).symmL ℝ s := by
  rw [TangentBundle.symmL_trivializationAt hs]
  change _ = mfderivWithin 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B p).symm (range (id : B → B)) (chartAt B p s)
  rw [Set.range_id, mfderivWithin_univ]
  rfl

theorem chartDensity_chartAt (p s : S) (hs : s ∈ (chartAt B p).source) :
    g.chartDensity b n (chartAt B p) s = g.density b n p s := by
  unfold chartDensity chartGram
  rw [chartInverse_chartAt p s hs]
  rfl

variable (c : OpenPartialHomeomorph S B)
variable (hf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c c.source)
variable (hb : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
include hf hb in
theorem chartInverse_forward (s : S) (hs : s ∈ c.source) (v : B) :
    chartInverse c s (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c s v) = v := by
  have h : c.symm ∘ c =ᶠ[𝓝 s] id :=
    (c.open_source.eventually_mem hs).mono fun _ ht => c.left_inv ht
  have e := h.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hp : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c s := (hf.contMDiffAt (c.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm (c s) :=
    (hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hq hp, mfderiv_id] at e
  exact DFunLike.congr_fun e v

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
include hf hb in
theorem forward_chartInverse (s : S) (hs : s ∈ c.source) (v : B) :
    (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c s : B →L[ℝ] B) (chartInverse c s v) = v := by
  have h : c ∘ c.symm =ᶠ[𝓝 (c s)] id :=
    (c.open_target.eventually_mem (c.map_source hs)).mono fun _ ht => c.right_inv ht
  have e := h.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hp : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c (c.symm (c s)) := by
    rw [c.left_inv hs]
    exact (hf.contMDiffAt (c.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm (c s) :=
    (hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hp hq, mfderiv_id] at e
  have h' : (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c (c.symm (c s)) : B →L[ℝ] B) (chartInverse c s v) = v :=
    DFunLike.congr_fun e v
  rwa [c.left_inv hs] at h'

include hf hb in
theorem chartDensity_pos (s : S) (hs : s ∈ c.source) : 0 < g.chartDensity b n c s := by
  have h (v : B) (hv : g.chartGram c s v v = 0) : v = 0 := by
    have hz : chartInverse c s v = 0 := by
      by_contra hn
      exact (g.pos s _ hn).ne' hv
    have he := forward_chartInverse c hf hb s hs v
    rw [hz] at he
    exact he.symm.trans (map_zero (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c s : B →L[ℝ] B))
  have hd : (g.chartGram c s).Nondegenerate := ⟨fun v hv => h v (hv v), fun v hv => h v (hv v)⟩
  exact mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (Real.sqrt_pos.2 (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hd)))

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
include hb in
theorem coord_change_smooth (d : OpenPartialHomeomorph S B)
    (df : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d d.source) (s : S) (hs : s ∈ c.source) (hd : s ∈ d.source) :
    ContDiffAt ℝ ∞ (d ∘ c.symm) (c s) := by
  have hp : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm (c s) :=
    hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))
  have hq : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d (c.symm (c s)) := by
    rw [c.left_inv hs]
    exact df.contMDiffAt (d.open_source.mem_nhds hd)
  exact contMDiffAt_iff_contDiffAt.mp (hq.comp (c s) hp)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
include hb in
theorem chartInverse_change (d : OpenPartialHomeomorph S B)
    (df : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d d.source) (db : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d.symm d.target)
    (s : S) (hs : s ∈ c.source) (hd : s ∈ d.source) (v : B) :
    chartInverse d s (fderiv ℝ (d ∘ c.symm) (c s) v) = chartInverse c s v := by
  have hp : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm (c s) :=
    (hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) d (c.symm (c s)) := by
    rw [c.left_inv hs]
    exact (df.contMDiffAt (d.open_source.mem_nhds hd)).mdifferentiableAt (by simp)
  have h := mfderiv_comp (c s) hq hp
  rw [mfderiv_eq_fderiv] at h
  have e : fderiv ℝ (d ∘ c.symm) (c s) v =
      (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) d (c.symm (c s)) : B →L[ℝ] B) (chartInverse c s v) :=
    DFunLike.congr_fun h v
  rw [c.left_inv hs] at e
  rw [e]
  exact chartInverse_forward d df db s hd _

include hb in
theorem chartDensity_change (d : OpenPartialHomeomorph S B)
    (df : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d d.source) (db : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d.symm d.target)
    (s : S) (hs : s ∈ c.source) (hd : s ∈ d.source) :
    g.chartDensity b n c s =
      |(fderiv ℝ (d ∘ c.symm) (c s)).det| * g.chartDensity b n d s := by
  let L := fderiv ℝ (d ∘ c.symm) (c s)
  have ht := chartInverse_change c hb d df db s hs hd
  have he : g.chartGram c s = (g.chartGram d s).comp L.toLinearMap L.toLinearMap := by
    ext v w
    change g.form s (chartInverse c s v) (chartInverse c s w) =
      g.form s (chartInverse d s (L v)) (chartInverse d s (L w))
    rw [ht, ht]
  have hd' : (LinearMap.BilinForm.toMatrix b (g.chartGram c s)).det =
      L.det ^ 2 * (LinearMap.BilinForm.toMatrix b (g.chartGram d s)).det := by
    rw [he, LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix]
    unfold ContinuousLinearMap.det
    ring
  unfold chartDensity
  rw [hd', abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  exact mul_left_comm _ _ _

include hf hb in
theorem chartDensity_continuous : ContinuousOn (g.chartDensity b n c) c.source := by
  intro s hs
  let d := chartAt B s
  have hd : s ∈ d.source := mem_chart_source B s
  have hc := (coord_change_smooth c hb d contMDiffOn_chart s hs hd).continuousAt_fderiv (by simp)
  have hdet : Continuous (fun L : B →L[ℝ] B => L.det) := by
    simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    apply Continuous.matrix_det
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    simp only [LinearMap.toMatrix_apply]
    let : FiniteDimensional ℝ B := Module.Finite.of_basis b
    exact (b.coord j).toContinuousLinearMap.continuous.comp (continuous_id.clm_apply continuous_const)
  have h₁ := (hdet.continuousAt.comp hc).abs.comp ((hf.contMDiffAt (c.open_source.mem_nhds hs)).continuousAt)
  have h₂ := (g.density_continuous b n s).continuousAt (d.open_source.mem_nhds hd)
  apply ContinuousAt.continuousWithinAt
  apply (h₁.mul h₂).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hs,d.open_source.mem_nhds hd] with x hx hx'
  exact (g.chartDensity_change b n c hb d contMDiffOn_chart contMDiffOn_chart_symm
    x hx hx').trans (congrArg (_ * ·) (g.chartDensity_chartAt b n s x hx'))

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [FiniteDimensional ℝ B] [SecondCountableTopology S]

private def localJac (_ : Unit) (s : S) := (g.chartDensity b n c s)⁻¹

omit [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S] [SecondCountableTopology S]
    [NormedSpace ℝ B] in
private theorem chart_image_measurable (p : S) {A : Set S} (ha : MeasurableSet A)
    (hi : A ⊆ (chartAt B p).source) : MeasurableSet ((chartAt B p) '' A) := by
  classical
  let d := chartAt B p
  have hm := d.symm.continuousOn.measurable_piecewise
    (continuousOn_const (c := p)) d.open_target.measurableSet
  rw [d.image_eq_target_inter_inv_preimage hi]
  apply (d.open_target.measurableSet.inter (ha.preimage hm)).congr
  ext z
  by_cases hz : z ∈ d.target <;> simp [Set.piecewise,hz]

include hf hb in
private theorem volume_overlap (p : S) {A : Set S} (ha : MeasurableSet A)
    (hp : A ⊆ (chartAt B p).source) (hc : A ⊆ c.source) :
    g.volume b n A = Gluing.patch b.addHaar (fun _ : Unit => c) (g.localJac b n c) () A := by
  let d := chartAt B p
  let f := c ∘ d.symm
  have e : f '' (d '' A) = c '' A := by
    rw [image_image]
    exact image_congr (fun s hs => by simp only [f, Function.comp_apply, d.left_inv (hp hs)])
  have hi : InjOn f (d '' A) := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    simp only [f, Function.comp_apply, d.left_inv (hp hs), d.left_inv (hp ht)] at h
    exact congrArg d (c.injOn (hc hs) (hc ht) h)
  have hd : ∀ z ∈ d '' A, HasFDerivWithinAt f (fderiv ℝ f z) (d '' A) z := by
    rintro _ ⟨s,hs,rfl⟩
    exact ((coord_change_smooth d contMDiffOn_chart_symm c hf s (hp hs) (hc hs)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hm := chart_image_measurable p ha hp
  rw [g.volume_spec b n p A ha hp, g.chartMeasure_image b n p ha hp,
    Gluing.patch_image _ _ _ _ ha hc, ← e,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul b.addHaar hm hd hi]
  apply setLIntegral_congr_fun hm
  rintro _ ⟨s,hs,rfl⟩
  have h := g.chartDensity_change b n d contMDiffOn_chart_symm c hf hb s (hp hs) (hc hs)
  rw [g.chartDensity_chartAt b n p s (hp hs)] at h
  simp only [weight, Gluing.weight, localJac, f, Function.comp_apply, d,
    (chartAt B p).left_inv (hp hs), c.left_inv (hc hs), inv_inv, h,
    ENNReal.ofReal_mul (abs_nonneg _)]

include hf hb in
private theorem restrict_volume_chart :
    (g.volume b n).restrict c.source =
      Gluing.patch b.addHaar (fun _ : Unit => c) (g.localJac b n c) () := by
  have h : ⋃ p : S, (chartAt B p).source = univ :=
    eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p,mem_chart_source B p⟩
  obtain ⟨K,hK,hcov⟩ := isOpen_iUnion_countable (fun x : S => (chartAt B x).source)
    (fun x => (chartAt B x).open_source)
  rw [h] at hcov
  apply Measure.ext_of_biUnion_eq_univ hK hcov
  intro p _
  ext A ha
  have hp := (chartAt B p).open_source.measurableSet
  have hc := c.open_source.measurableSet
  let Y := A ∩ (chartAt B p).source
  have hy := ha.inter hp
  rw [Measure.restrict_apply ha, Measure.restrict_apply ha, Measure.restrict_apply hy,
    g.volume_overlap b n c hf hb p (hy.inter hc) (inter_subset_left.trans inter_subset_right)
      inter_subset_right, Gluing.patch_apply _ _ _ _ (hy.inter hc), Gluing.patch_apply _ _ _ _ hy]
  have he : c.symm ⁻¹' (Y ∩ c.source) ∩ c.target = c.symm ⁻¹' Y ∩ c.target := by
    ext z
    exact ⟨fun hz => ⟨hz.1.1,hz.2⟩, fun hz => ⟨⟨hz.1,c.map_target hz.2⟩,hz.2⟩⟩
  rw [he]

/-- Arbitrary smooth coordinates give inverse density data for the
original metric volume. The reference basis and factorial are fixed. -/
def chartInverseDensity (hf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c c.source)
    (hb : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target) :
    DensityChart.InverseDensity (g.volume b n) b.addHaar c :=
  Gluing.inverseDensity b.addHaar (fun _ : Unit => c) (g.localJac b n c) (g.volume b n) ()
    (g.restrict_volume_chart b n c hf hb)
    (fun s hs => inv_pos.mpr (g.chartDensity_pos b n c hf hb s hs))
    ((g.chartDensity_continuous b n c hf hb).inv₀ fun s hs =>
      (g.chartDensity_pos b n c hf hb s hs).ne')

@[simp] theorem chartInverseDensity_J (s : S) :
    (g.chartInverseDensity b n c hf hb).J s = (g.chartDensity b n c s)⁻¹ := rfl

end NonlinearBKNMorphism.Bochner.MetricTensor
