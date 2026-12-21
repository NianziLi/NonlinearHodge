import NonlinearBKNMorphism.Analysis.Bochner.GlobalEnergy

/-!
# Hermitian volume from local Gram determinants

In the real chart centered at x, use the Haar measure normalized by a
fixed real basis and the density n! times the square root of the Gram
determinant. On overlaps the absolute Jacobian of the coordinate change
is precisely the ratio of these densities. The local measures therefore
agree, and a disjoint refinement of a countable atlas glues them.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter Set MeasureTheory TopologicalSpace
open scoped Manifold Topology ContDiff ENNReal

universe u v w z

section RealMetric

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]

local notation "TS" => TangentBundle 𝓘(ℝ,B) S
local notation "E" => 𝓘(ℝ,B)

/-- A continuous Riemannian metric, used below for the real part of
the Hermitian metric. Symmetry is not needed in the change of variables. -/
structure MetricTensor (B S : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S] where
  form : S → LinearMap.BilinForm ℝ B
  symm : ∀ s v w, form s v w = form s w v
  pos : ∀ s v, v ≠ 0 → 0 < form s v v
  regular : ∀ (s : S) (p q : S → B), ContinuousAt (fun y => (⟨y,p y⟩ : TangentBundle 𝓘(ℝ,B) S)) s →
    ContinuousAt (fun y => (⟨y,q y⟩ : TangentBundle 𝓘(ℝ,B) S)) s →
    ContinuousAt (fun y => form y (p y) (q y)) s

namespace MetricTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
   (g : MetricTensor B S) (b : Module.Basis ι ℝ B) (n : ℕ)

private def inverse (x s : S) : B →ₗ[ℝ] B :=
  ((trivializationAt B (TangentSpace E) x).symmL ℝ s).toLinearMap

private def gram (x s : S) : LinearMap.BilinForm ℝ B :=
  (g.form s).comp (inverse (B := B) x s) (inverse (B := B) x s)

/-- In the normalization of §3 the metric density is multiplied by n!,
since the base volume is the top power without division by n!. -/
def density (x s : S) : ℝ :=
  n.factorial * Real.sqrt |(LinearMap.BilinForm.toMatrix b (g.gram x s)).det|

theorem density_pos (x s : S) (hs : s ∈ (chartAt B x).source) : 0 < g.density b n x s := by
  have h (v : B) (hv : g.gram x s v v = 0) : v = 0 := by
    have hz : inverse (B := B) x s v = 0 := by
      by_contra hn
      exact (g.pos s _ hn).ne' hv
    let T := trivializationAt B (TangentSpace E) x
    have h' : T.symmL ℝ s v = 0 := hz
    rw [← T.continuousLinearMapAt_symmL (R := ℝ) hs v, h', map_zero]
  have hd : (g.gram x s).Nondegenerate := ⟨fun v hv => h v (hv v), fun v hv => h v (hv v)⟩
  exact mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (Real.sqrt_pos.2 (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hd)))

theorem density_continuous (x : S) : ContinuousOn (g.density b n x) (chartAt B x).source := by
  intro s hs
  let T := trivializationAt B (TangentSpace E) x
  have hp (v : B) : ContinuousAt (fun y => (⟨y, inverse (B := B) x y v⟩ : TS)) s := by
    apply (T.continuousAt_symm_prodMk_left (v := v) hs).congr_of_eventuallyEq
    filter_upwards [T.open_baseSet.mem_nhds hs] with y hy
    change (⟨y, T.symmL ℝ y v⟩ : TS) = _
    rw [T.symmL_apply (R := ℝ) hy, T.mk_symm hy]
  have hG : ContinuousAt (fun y => LinearMap.BilinForm.toMatrix b (g.gram x y)) s := by
    apply continuousAt_pi.mpr
    intro j
    apply continuousAt_pi.mpr
    intro k
    simp only [LinearMap.BilinForm.toMatrix_apply]
    exact g.regular s (fun y => inverse (B := B) x y (b j))
      (fun y => inverse (B := B) x y (b k)) (hp _) (hp _)
  have hd : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := continuous_id.matrix_det
  exact (continuousAt_const.mul (hd.continuousAt.comp hG).abs.sqrt).continuousWithinAt

private theorem transition (x y s : S) (hx : s ∈ (chartAt B x).source)
    (hy : s ∈ (chartAt B y).source) :
    let f := (chartAt B y) ∘ (chartAt B x).symm
    let L := fderiv ℝ f (chartAt B x s)
    HasFDerivAt f L (chartAt B x s) ∧
    ∀ v : B, inverse (B := B) y s (L v) = inverse (B := B) x s v := by
  let c := chartAt B x
  let d := chartAt B y
  have hf : ContMDiffAt E E ∞ c.symm (c s) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hh : ContMDiffAt E E ∞ d (c.symm (c s)) := by
    rw [c.left_inv hx]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
  have h := contMDiffAt_iff_contDiffAt.mp (hh.comp (c s) hf)
  refine ⟨(h.differentiableAt (by simp)).hasFDerivAt, ?_⟩
  intro v
  let T := trivializationAt B (TangentSpace E) y
  have h₁ : (mfderiv E E c.symm (c s) : B →L[ℝ] B) =
      (trivializationAt B (TangentSpace E) x).symmL ℝ s := by
    rw [TangentBundle.symmL_trivializationAt hx]
    change _ = mfderivWithin E E c.symm (range (id : B → B)) (c s)
    rw [Set.range_id, mfderivWithin_univ]
  have h₂ : fderiv ℝ (d ∘ c.symm) (c s) v =
      T.continuousLinearMapAt ℝ s (inverse (B := B) x s v) := by
    have hc := mfderiv_comp (c s) (hh.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, c.left_inv hx] at hc
    change _ = (trivializationAt B (TangentSpace E) y).continuousLinearMapAt ℝ s _
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
    change _ = mfderiv E E d s ((trivializationAt B (TangentSpace E) x).symmL ℝ s v)
    rw [← h₁]
    exact DFunLike.congr_fun hc v
  change T.symmL ℝ s (fderiv ℝ (d ∘ c.symm) (c s) v) = _
  rw [h₂]
  exact T.symmL_continuousLinearMapAt (R := ℝ) hy (inverse (B := B) x s v)

/-- Covariance of the density, including the sign-independent absolute
Jacobian required in the measure-theoretic change of variables. -/
theorem density_change (x y s : S) (hx : s ∈ (chartAt B x).source)
    (hy : s ∈ (chartAt B y).source) :
    let L := fderiv ℝ ((chartAt B y) ∘ (chartAt B x).symm) (chartAt B x s)
    g.density b n x s = |L.det| * g.density b n y s := by
  let L := fderiv ℝ ((chartAt B y) ∘ (chartAt B x).symm) (chartAt B x s)
  have ht := (transition x y s hx hy).2
  have he : g.gram x s = (g.gram y s).comp L.toLinearMap L.toLinearMap := by
    ext v w
    change g.form s (inverse (B := B) x s v) (inverse (B := B) x s w) =
      g.form s (inverse (B := B) y s (L v)) (inverse (B := B) y s (L w))
    rw [ht, ht]
  have hd : (LinearMap.BilinForm.toMatrix b (g.gram x s)).det =
      L.det ^ 2 * (LinearMap.BilinForm.toMatrix b (g.gram y s)).det := by
    rw [he, LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix]
    unfold ContinuousLinearMap.det
    ring
  unfold density
  rw [hd, abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  exact mul_left_comm _ _ _


section Hermitian

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [IsManifold 𝓘(ℂ, B) 1 S]

/-- Complex linearity of a coordinate change on real tangent vectors. -/
private theorem change_smul {y z : S} (hy : y ∈ (chartAt B z).source) (a : ℂ) (v : B) :
    tangentCoordChange E y z y (a • v) = a • tangentCoordChange E y z y v := by
  let c := chartAt B y
  let d := chartAt B z
  have hc : y ∈ c.source := mem_chart_source _ _
  have hf : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 c.symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have hh : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 d (c.symm (c y)) := by
    rw [c.left_inv hc]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
  have h := (contMDiffAt_iff_contDiffAt.mp (hh.comp (c y) hf)).differentiableAt (by simp)
  change fderivWithin ℝ (d ∘ c.symm) (range (id : B → B)) (c y) (a • v) =
    a • fderivWithin ℝ (d ∘ c.symm) (range (id : B → B)) (c y) v
  rw [range_id, fderivWithin_univ, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (d ∘ c.symm) (c y)) a v

/-- Multiplication by a fixed complex scalar preserves continuity of a
real tangent field, by complex linearity of the chart changes. -/
theorem continuousAt_smul (s : S) (a : ℂ) (p : S → B)
    (hp : ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s) :
    ContinuousAt (fun y => (⟨y,a • p y⟩ : TS)) s := by
  rw [FiberBundle.continuousAt_totalSpace] at hp ⊢
  refine ⟨hp.1, (continuousAt_const (y := a) |>.smul hp.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt B s).open_source.mem_nhds (mem_chart_source B s)] with y hy
  exact change_smul hy a (p y)

/-- A real metric and a pointwise unitary frame determine both continuous
contravariant tensors. No regularity of the frame is required. -/
theorem hermitian [FiniteDimensional ℂ B] {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B}
    (hunit : ∀ s i j, g.form s (realFrame (fr s) i) (realFrame (fr s) j) =
      if i = j then 1 else 0) : ContinuousHermitian fr := by
  apply ContinuousHermitian.of_metric g.form hunit
  intro s p q hp hq
  exact ⟨g.regular s p q hp hq,
    g.regular s (fun y => Complex.I • p y) q (continuousAt_smul s Complex.I p hp) hq⟩

end Hermitian

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]

private theorem measurable_preimage {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U] [MeasurableSpace V]
    [BorelSpace U] [BorelSpace V] {c : U → V} {D : Set U}
    (hc : ContinuousOn c D) (hd : MeasurableSet D) (v : V)
    {A : Set V} (ha : MeasurableSet A) : MeasurableSet (c ⁻¹' A ∩ D) := by
  classical
  have hm := hc.measurable_piecewise (continuousOn_const (c := v)) hd
  apply (ha.preimage hm).inter hd |>.congr
  ext x
  by_cases hx : x ∈ D <;> simp [hx]

omit [NormedSpace ℝ B] [IsManifold E ∞ S] in
private theorem image_measurable (x : S) {A : Set S} (ha : MeasurableSet A)
    (hx : A ⊆ (chartAt B x).source) : MeasurableSet ((chartAt B x) '' A) := by
  rw [(chartAt B x).image_eq_target_inter_inv_preimage hx, inter_comm]
  exact measurable_preimage (chartAt B x).symm.continuousOn
    (chartAt B x).open_target.measurableSet x ha

def weight (x : S) (z : B) : ℝ≥0∞ := ENNReal.ofReal (g.density b n x ((chartAt B x).symm z))

/-- The local measure on S, extended by zero off the source of the chart. -/
def chartMeasure (x : S) : Measure S :=
  let c := chartAt B x
  Measure.map c.symm ((b.addHaar.withDensity (g.weight b n x)).restrict c.target)

theorem chartMeasure_apply (x : S) {A : Set S} (ha : MeasurableSet A) :
    g.chartMeasure b n x A =
      ∫⁻ z in (chartAt B x).symm ⁻¹' A ∩ (chartAt B x).target, g.weight b n x z ∂b.addHaar := by
  let c := chartAt B x
  have hm := c.open_target.measurableSet
  have hf : AEMeasurable c.symm ((b.addHaar.withDensity (g.weight b n x)).restrict c.target) :=
    c.symm.continuousOn.aemeasurable hm
  change (Measure.map c.symm ((b.addHaar.withDensity (g.weight b n x)).restrict c.target)) A = _
  have hp : MeasurableSet (c.symm ⁻¹' A ∩ c.target) :=
    measurable_preimage c.symm.continuousOn hm x ha
  rw [Measure.map_apply_of_aemeasurable hf ha, Measure.restrict_apply' hm, withDensity_apply _ hp]

theorem chartMeasure_image (x : S) {A : Set S} (ha : MeasurableSet A)
    (hx : A ⊆ (chartAt B x).source) :
    g.chartMeasure b n x A =
      ∫⁻ z in (chartAt B x) '' A, g.weight b n x z ∂b.addHaar := by
  rw [chartMeasure_apply g b n x ha, (chartAt B x).image_eq_target_inter_inv_preimage hx, inter_comm]

variable [FiniteDimensional ℝ B]

/-- On a Borel subset of an overlap the two chart formulas give the same measure. -/
theorem overlap (x y : S) {A : Set S} (ha : MeasurableSet A)
    (hx : A ⊆ (chartAt B x).source) (hy : A ⊆ (chartAt B y).source) :
    g.chartMeasure b n x A = g.chartMeasure b n y A := by
  let c := chartAt B x
  let d := chartAt B y
  let f := d ∘ c.symm
  have e : f '' (c '' A) = d '' A := by
    rw [image_image]
    exact image_congr (fun s hs => by simp only [f, Function.comp_apply, c.left_inv (hx hs)])
  have hi : InjOn f (c '' A) := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    simp only [f, Function.comp_apply, c.left_inv (hx hs), c.left_inv (hx ht)] at h
    exact congrArg c (d.injOn (hy hs) (hy ht) h)
  have hd : ∀ z ∈ c '' A, HasFDerivWithinAt f (fderiv ℝ f z) (c '' A) z := by
    rintro _ ⟨s,hs,rfl⟩
    exact (transition x y s (hx hs) (hy hs)).1.hasFDerivWithinAt
  rw [chartMeasure_image g b n x ha hx, chartMeasure_image g b n y ha hy, ← e,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul b.addHaar (image_measurable x ha hx)
      hd hi (g.weight b n y)]
  apply setLIntegral_congr_fun (image_measurable x ha hx)
  rintro _ ⟨s,hs,rfl⟩
  have h := g.density_change b n x y s (hx hs) (hy hs)
  simp only [weight, f, Function.comp_apply, c, d, (chartAt B x).left_inv (hx hs),
    (chartAt B y).left_inv (hy hs), h, ENNReal.ofReal_mul (abs_nonneg _)]

/-- A measure given by the metric densities in the preferred charts. -/
def IsVolume (μ : Measure S) : Prop :=
  ∀ (x : S) (A : Set S), MeasurableSet A → A ⊆ (chartAt B x).source →
    μ A = g.chartMeasure b n x A

variable [SecondCountableTopology S]

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [FiniteDimensional ℝ B] [NormedSpace ℝ B] [IsManifold E ∞ S] in
private theorem countable_cover [Nonempty S] :
    ∃ r : ℕ → S, ⋃ i, (chartAt B (r i)).source = univ := by
  have h : ⋃ s : S, (chartAt B s).source = univ :=
    eq_univ_of_forall fun s => mem_iUnion.mpr ⟨s,mem_chart_source B s⟩
  obtain ⟨T,hT,hcover⟩ := isOpen_iUnion_countable (fun x : S => (chartAt B x).source)
    (fun x => (chartAt B x).open_source)
  rw [h] at hcover
  have hn : T.Nonempty := by
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨y,hy,-⟩ := mem_iUnion₂.mp (show s ∈ ⋃ x ∈ T, (chartAt B x).source by rw [hcover]; trivial)
    exact ⟨y,hy⟩
  obtain ⟨r,rfl⟩ := hT.exists_eq_range hn
  exact ⟨r, by simpa only [biUnion_range] using hcover⟩

/-- A countable disjoint refinement constructs a global measure. Its
uniqueness shows that the refinement did not affect the answer. -/
theorem existsUnique_volume : ∃! μ : Measure S, g.IsVolume b n μ := by
  cases isEmpty_or_nonempty S with
  | inl h =>
    refine ⟨0, ?_, ?_⟩
    · intro x
      exact isEmptyElim x
    · intro μ _
      ext A hA
      simp [Set.eq_empty_of_isEmpty A]
  | inr h =>
    obtain ⟨r,hr⟩ := countable_cover (B := B) (S := S)
    let U (i : ℕ) := (chartAt B (r i)).source
    let D := disjointed U
    have hd : ∀ i, MeasurableSet (D i) :=
      MeasurableSet.disjointed (fun i => (chartAt B (r i)).open_source.measurableSet)
    have hd' : ⋃ i, D i = univ := iUnion_disjointed.trans hr
    let μ : Measure S := Measure.sum fun i => (g.chartMeasure b n (r i)).restrict (D i)
    have hμ : g.IsVolume b n μ := by
      intro x A ha hx
      have hg := Measure.restrict_iUnion_apply (μ := g.chartMeasure b n x)
        (disjoint_disjointed U) hd ha
      rw [hd', Measure.restrict_univ] at hg
      rw [hg, Measure.sum_apply _ ha]
      apply tsum_congr
      intro i
      rw [Measure.restrict_apply ha, Measure.restrict_apply ha]
      exact g.overlap b n (r i) x (ha.inter (hd i))
        (inter_subset_right.trans (disjointed_le U i)) (inter_subset_left.trans hx)
    refine ⟨μ,hμ,fun ν hν => Measure.ext_of_iUnion_eq_univ hr fun i => ?_⟩
    ext A hA
    have hm := hA.inter (chartAt B (r i)).open_source.measurableSet
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      hν (r i) _ hm inter_subset_right, hμ (r i) _ hm inter_subset_right]

def volume : Measure S := (g.existsUnique_volume b n).choose

theorem volume_spec : g.IsVolume b n (g.volume b n) :=
  (g.existsUnique_volume b n).choose_spec.1

/-- The restriction to every preferred chart agrees with the original
chart measure, including charts omitted by the countable refinement. -/
theorem restrict_volume (x : S) : (g.volume b n).restrict (chartAt B x).source =
    g.chartMeasure b n x := by
  let c := chartAt B x
  ext A ha
  rw [Measure.restrict_apply ha, g.volume_spec b n x _ (ha.inter c.open_source.measurableSet)
    inter_subset_right, chartMeasure_apply _ _ _ _ (ha.inter c.open_source.measurableSet),
    chartMeasure_apply _ _ _ _ ha]
  have he : c.symm ⁻¹' (A ∩ c.source) ∩ c.target = c.symm ⁻¹' A ∩ c.target := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,c.map_target h.2⟩,h.2⟩⟩
  rw [he]

/-- The change in the normalization of Haar measure cancels the
change in the Gram determinant for any two real reference bases. -/
theorem volume_basis {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ B) :
    g.volume b n = g.volume c n := by
  let e := b.indexEquiv c
  let L := b.equiv c e
  let δ := LinearMap.det L.toLinearMap
  have hδ : δ ≠ 0 := by
    have h := (L.isUnit_det b b).ne_zero
    rw [LinearMap.det_toMatrix] at h
    exact h
  have hμ : c.addHaar = ENNReal.ofReal |δ⁻¹| • b.addHaar := by
    have h := b.map_addHaar L.toContinuousLinearEquiv
    change Measure.map L.toLinearMap b.addHaar = (b.map (b.equiv c e)).addHaar at h
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar b.addHaar hδ,
      Module.Basis.map_equiv, Module.Basis.addHaar_reindex] at h
    exact h.symm
  have hd (x s : S) : g.density c n x s = |δ| * g.density b n x s := by
    let G := g.gram x s
    have he : Matrix.reindex e.symm e.symm (LinearMap.BilinForm.toMatrix c G) =
        LinearMap.BilinForm.toMatrix b (G.comp L.toLinearMap L.toLinearMap) := by
      ext i j
      simp [Matrix.reindex_apply, LinearMap.BilinForm.toMatrix_apply, L]
    have h : (LinearMap.BilinForm.toMatrix c G).det =
        δ ^ 2 * (LinearMap.BilinForm.toMatrix b G).det := by
      rw [← Matrix.det_reindex_self e.symm, he, LinearMap.BilinForm.toMatrix_comp b b,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
      unfold δ
      ring
    unfold density
    rw [h, abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
    exact mul_left_comm _ _ _
  apply (g.existsUnique_volume c n).unique _ (g.volume_spec c n)
  intro x A ha hx
  have hw : g.weight c n x = fun z => ENNReal.ofReal |δ| * g.weight b n x z := by
    ext z
    unfold weight
    rw [hd, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [g.volume_spec b n x A ha hx, g.chartMeasure_image b n x ha hx,
    g.chartMeasure_image c n x ha hx, hμ, hw, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ hδ, abs_one,
    ENNReal.ofReal_one, one_mul]

/-- The direct image of the intrinsic volume is the metric density times
the reference Haar measure in each preferred chart. -/
theorem map_volume (x : S) :
    Measure.map (chartAt B x) ((g.volume b n).restrict (chartAt B x).source) =
      (b.addHaar.restrict (chartAt B x).target).withDensity (g.weight b n x) := by
  let c := chartAt B x
  have hm := c.open_target.measurableSet
  let m := b.addHaar.withDensity (g.weight b n x)
  have hc : AEMeasurable c ((g.volume b n).restrict (chartAt B x).source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  rw [g.restrict_volume b n x] at hc ⊢
  have hf : AEMeasurable c.symm (m.restrict c.target) := c.symm.continuousOn.aemeasurable hm
  change Measure.map c (Measure.map c.symm (m.restrict c.target)) = _
  have hc' : AEMeasurable c (Measure.map c.symm (m.restrict c.target)) := hc
  rw [hc'.map_map_of_aemeasurable hf, ← restrict_withDensity hm]
  have h : c ∘ c.symm =ᵐ[m.restrict c.target] id := by
    filter_upwards [ae_restrict_mem (μ := m) hm] with y hy
    exact c.right_inv hy
  rw [Measure.map_congr h, Measure.map_id]

private theorem map_with_weight {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {m : Measure U} {c : U → V} (hc : AEMeasurable c m)
    {f : V → ℝ≥0∞} (hf : AEMeasurable f (m.map c)) {j : U → ℝ≥0∞}
    (hj : j =ᵐ[m] f ∘ c) : Measure.map c (m.withDensity j) = (m.map c).withDensity f := by
  ext A ha
  have hp := hc.mono_ac (withDensity_absolutelyContinuous m j)
  rw [Measure.map_apply_of_aemeasurable hp ha,
    withDensity_apply₀ _ (hc.nullMeasurableSet_preimage ha), withDensity_apply _ ha,
    Measure.restrict_map_of_aemeasurable hc ha]
  have hh : AEMeasurable f ((m.restrict (c ⁻¹' A)).map c) := by
    rw [← Measure.restrict_map_of_aemeasurable hc ha]
    exact hf.restrict
  rw [lintegral_map' hh hc.restrict]
  exact lintegral_congr_ae (ae_restrict_of_ae hj)

/-- The Jacobian data used for integration by parts and energy identities
are determined by the metric itself. -/
def inverseDensity (x : S) :
    DensityChart.InverseDensity (g.volume b n) b.addHaar (chartAt B x) where
  J s := (g.density b n x s)⁻¹
  positive s hs := inv_pos.mpr (g.density_pos b n x s hs)
  regular := (g.density_continuous b n x).inv₀ (fun s hs => (g.density_pos b n x s hs).ne')
  pushforward := by
    let c := chartAt B x
    let m := (g.volume b n).restrict c.source
    let r (z : B) := g.density b n x (c.symm z)
    let f (z : B) := ENNReal.ofReal ((r z)⁻¹)
    have hd : ContinuousOn r c.target :=
      (g.density_continuous b n x).comp c.symm.continuousOn (fun _ hz => c.map_target hz)
    have hpos (z : B) (hz : z ∈ c.target) : 0 < r z :=
      g.density_pos b n x _ (c.map_target hz)
    have hρ : AEMeasurable (g.weight b n x) (b.addHaar.restrict c.target) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hd.aemeasurable c.open_target.measurableSet)
    have hf : AEMeasurable f (b.addHaar.restrict c.target) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hd.inv₀ (fun z hz => (hpos z hz).ne')).aemeasurable c.open_target.measurableSet)
    have hc : AEMeasurable c m := c.continuousOn.aemeasurable c.open_source.measurableSet
    have hmap : m.map c = (b.addHaar.restrict c.target).withDensity (g.weight b n x) :=
      g.map_volume b n x
    have hf' : AEMeasurable f (m.map c) := by
      rw [hmap]
      exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
    have hj : (fun s => ENNReal.ofReal ((g.density b n x s)⁻¹)) =ᵐ[m] f ∘ c := by
      filter_upwards [ae_restrict_mem (μ := g.volume b n) c.open_source.measurableSet] with s hs
      simp only [Function.comp_apply, f, r, c.left_inv hs]
    rw [map_with_weight hc hf' hj, hmap, ← withDensity_mul₀ hρ hf]
    have he : (g.weight b n x) * f =ᵐ[b.addHaar.restrict c.target] 1 := by
      filter_upwards [ae_restrict_mem (μ := b.addHaar) c.open_target.measurableSet] with z hz
      change ENNReal.ofReal (r z) * ENNReal.ofReal ((r z)⁻¹) = 1
      rw [← ENNReal.ofReal_mul (hpos z hz).le, mul_inv_cancel₀ (hpos z hz).ne', ENNReal.ofReal_one]
    rw [withDensity_congr_ae he, withDensity_one]

theorem locallyFinite : IsLocallyFiniteMeasure (g.volume b n) :=
  locallyFinite_of_jacobians (g.inverseDensity b n)

theorem openPos : (g.volume b n).IsOpenPosMeasure :=
  openPos_of_jacobians (g.inverseDensity b n)

end MetricTensor
end RealMetric

section Applications

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
  (fr : S → Module.Basis (Fin n) ℂ B)
  [IsManifold 𝓘(ℝ, B) ∞ S] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (m : MetricTensor B S)
  (hunit : ∀ s i j, m.form s (realFrame (fr s) i) (realFrame (fr s) j) =
    if i = j then 1 else 0) (hn : 0 < n)

local notation "vol" => m.volume (Module.finBasis ℝ B) n

include hunit hn in
/-- Corollary 3.3 with the metric volume. The two integrated energies and
both degrees are computed using the same Hermitian metric. -/
theorem metricBKNEnergy (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : ContinuousForm W) :
    (∫ s, partialOpSq g u A (fr s) s ∂vol) - (∫ s, dbarOpSq g u D (fr s) s ∂vol) =
      (n : ℝ) * (degree vol fr (sectionForm u W) - degree vol fr (horizontalForm u H W)) :=
  globalBKNEnergy g u H W fr vol _ (m.inverseDensity _ n) hn (m.hermitian hunit) A D hA hD hW hc

include hunit hn in
/-- Theorem 3.12 for a section annihilated by the quotient Dolbeault operator.
The uniform lower bound holds also for negative constants. -/
theorem metric_degree_obstruction (D : QuotientDbar P) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : ContinuousForm W)
    (hu : ∀ s, dbar P u D s = 0) :
    (∫ s, partialSq g u H (fr s) s ∂vol) +
        (∫ s, horizontalTrace (P := P) H W fr (u.map s) ∂vol) =
      (n : ℝ) * degree vol fr (sectionForm u W) ∧
    ((∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      0 ≤ degree vol fr (sectionForm u W) ∧
      (degree vol fr (sectionForm u W) = 0 ↔
        IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0})) ∧
    ∀ κ : ℝ, (∀ s, κ ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      κ / n * (vol).real Set.univ ≤ degree vol fr (sectionForm u W) :=
  global_degree_obstruction g u H W fr vol _ (m.inverseDensity _ n) hn (m.hermitian hunit)
    hW hc ((holomorphicSection_iff_dbar u H D hD).mpr hu)

end Applications

end NonlinearBKNMorphism.Bochner
