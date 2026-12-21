import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerVolumeDensity
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) 1 Y] [CompactSpace Y] [T2Space Y]

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. This is the overlap estimate in the proof of Poincaré's
   inequality. The constants a and b may be the two local averages.
   The common energy E can vanish. -/
lemma transferSquaredDeviation {ω : Forms n Y} (hω : Kahler ω)
    {U W : Set Y} (hU : IsOpen U) (hW : IsOpen W)
    (hint : (U ∩ W).Nonempty) {f : Y → ℝ} (hf : Continuous f)
    {a b A B E : ℝ}
    (ha : (∫ y in U, (f y - a)^2 ∂(kahlerVolume ω)) ≤ A * E)
    (hb : (∫ y in W, (f y - b)^2 ∂(kahlerVolume ω)) ≤ B * E) :
    (∫ y in W, (f y - a)^2 ∂(kahlerVolume ω)) ≤
      (2 * B + 2 * (kahlerVolume ω W).toReal *
        ((2 * A + 2 * B) / (kahlerVolume ω (U ∩ W)).toReal)) * E := by
  let μ := kahlerVolume ω
  letI : IsFiniteMeasure μ := volume_finite hω
  obtain ⟨x,hx⟩ := hint
  have hp : 0 < (μ (U ∩ W)).toReal := by
    exact ENNReal.toReal_pos
      (volume_pos hω (hU.inter hW).measurableSet
        ((hU.inter hW).mem_nhds hx)).ne' (measure_ne_top μ _)
  have hsq (c : ℝ) (s : Set Y) :
      Integrable (fun y => (f y - c)^2) (μ.restrict s) := by
    have hc : Continuous (fun y => (f y - c)^2) :=
      (hf.sub continuous_const).pow 2
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hmono (c : ℝ) {s t : Set Y} (hst : s ⊆ t) :
      (∫ y in s, (f y - c)^2 ∂μ) ≤ ∫ y in t, (f y - c)^2 ∂μ := by
    exact integral_mono_measure (Measure.restrict_mono hst (le_refl μ))
      (ae_of_all _ fun y => sq_nonneg (f y - c)) (hsq c t)
  have hconst (s : Set Y) (c : ℝ) :
      (∫ _ in s, c ∂μ) = (μ s).toReal * c := by
    rw [integral_const, smul_eq_mul]
    change (μ.restrict s Set.univ).toReal * c = _
    rw [Measure.restrict_apply_univ]
  have htwo : (0 : ℝ) ≤ 2 := by linarith
  have hab : (a - b)^2 ≤ (2 * (A * E) + 2 * (B * E)) /
      (μ (U ∩ W)).toReal := by
    apply (le_div_iff₀ hp).2
    rw [mul_comm, ← hconst]
    calc
      _ ≤ ∫ y in U ∩ W, 2 * (f y - a)^2 + 2 * (f y - b)^2 ∂μ := by
        apply integral_mono (integrable_const _)
          (((hsq a _).const_mul 2).add ((hsq b _).const_mul 2))
        intro y
        change (a - b)^2 ≤ 2 * (f y - a)^2 + 2 * (f y - b)^2
        nlinarith only [sq_nonneg (2 * f y - a - b)]
      _ ≤ 2 * (A * E) + 2 * (B * E) := by
        rw [integral_add ((hsq a _).const_mul 2) ((hsq b _).const_mul 2),
          integral_const_mul, integral_const_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left ((hmono a Set.inter_subset_left).trans ha) htwo)
          (mul_le_mul_of_nonneg_left ((hmono b Set.inter_subset_right).trans hb) htwo)
  calc
    _ ≤ ∫ y in W, 2 * (f y - b)^2 + 2 * (a - b)^2 ∂μ := by
      apply integral_mono (hsq a W)
        (((hsq b W).const_mul 2).add (integrable_const _))
      intro y
      change (f y - a)^2 ≤ 2 * (f y - b)^2 + 2 * (a - b)^2
      nlinarith only [sq_nonneg (f y + a - 2 * b)]
    _ = 2 * (∫ y in W, (f y - b)^2 ∂μ) +
        (μ W).toReal * (2 * (a - b)^2) := by
      rw [integral_add ((hsq b W).const_mul 2) (integrable_const _),
        integral_const_mul, hconst]
    _ ≤ 2 * (B * E) + (μ W).toReal *
        (2 * ((2 * (A * E) + 2 * (B * E)) / (μ (U ∩ W)).toReal)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb htwo)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab htwo)
          ENNReal.toReal_nonneg)
    _ = (2 * B + 2 * (kahlerVolume ω W).toReal *
        ((2 * A + 2 * B) / (kahlerVolume ω (U ∩ W)).toReal)) * E := by
      dsimp only [μ]
      ring

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

private lemma meanZeroSquare_le_shift {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f)
    (hz : (∫ x, f x ∂μ) = 0) (a : ℝ) :
    (∫ x, (f x)^2 ∂μ) ≤ ∫ x, (f x - a)^2 ∂μ := by
  have hi : Integrable f μ :=
    integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)
  have hc : Continuous (fun x => (f x)^2) := hf.pow 2
  have hi2 : Integrable (fun x => (f x)^2) μ :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have he : (fun x => (f x - a)^2) =
      (fun x => (f x)^2 - (2 * a) * f x + a^2) := by
    funext x
    ring
  have hsub : Integrable (fun x => (f x)^2 - (2 * a) * f x) μ :=
    hi2.sub (hi.const_mul (2 * a))
  rw [he, integral_add hsub (integrable_const (a^2)),
    integral_sub hi2 (hi.const_mul (2 * a)), integral_const_mul, hz,
    mul_zero, sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg a)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) 1 Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y]

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. Propagate the estimate with a fixed centre across intersecting
   open sets. Connectedness reaches every point and compactness supplies a
   finite subcover. The local centres can depend on the function, while the
   estimates are uniform over the whole family. -/
lemma globalSquaredEstimate {ω : Forms n Y} (hω : Kahler ω)
    {ι : Type*} (f : ι → Y → ℝ) (E : ι → ℝ)
    (hf : ∀ i, Continuous (f i)) (hE : ∀ i, 0 ≤ E i)
    (hloc : ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ∃ A : ℝ, ∀ i, ∃ a : ℝ,
        (∫ y in U, (f i y - a)^2 ∂(kahlerVolume ω)) ≤ A * E i) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, (∫ y, f i y ∂(kahlerVolume ω)) = 0 →
      (∫ y, (f i y)^2 ∂(kahlerVolume ω)) ≤ K * E i := by
  classical
  let μ := kahlerVolume ω
  letI : IsFiniteMeasure μ := volume_finite hω
  obtain ⟨p⟩ := (inferInstance : Nonempty Y)
  obtain ⟨U,hU,hp,A,hA⟩ := hloc p
  let a (i : ι) : ℝ := (hA i).choose
  let good : Set Y → Prop := fun W => ∃ B : ℝ, ∀ i,
    (∫ y in W, (f i y - a i)^2 ∂μ) ≤ B * E i
  have hbase : good U := ⟨A, fun i => (hA i).choose_spec⟩
  let S : Set Y := {x | ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ good W}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨W,hW,hxW,hgood⟩ := hx
    exact mem_of_superset (hW.mem_nhds hxW) (fun _ hy => ⟨W,hW,hy,hgood⟩)
  have hsc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change x ∉ S at hx
    obtain ⟨W,hW,hxW,B,hB⟩ := hloc x
    refine mem_of_superset (hW.mem_nhds hxW) ?_
    intro y hy
    change y ∉ S
    rintro ⟨V,hV,hyV,C,hC⟩
    apply hx
    refine ⟨W,hW,hxW,2 * B + 2 * (μ W).toReal *
      ((2 * C + 2 * B) / (μ (V ∩ W)).toReal),?_⟩
    intro i
    obtain ⟨b,hb⟩ := hB i
    exact transferSquaredDeviation hω hV hW ⟨y,hyV,hy⟩ (hf i) (hC i) hb
  have hall (x : Y) : ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ good W := by
    change x ∈ S
    by_contra hx
    have hpS : p ∈ S := ⟨U,hU,hp,hbase⟩
    have h := isPreconnected_univ S Sᶜ hs hsc (by simp)
      ⟨p,Set.mem_univ _,hpS⟩ ⟨x,Set.mem_univ _,hx⟩
    simpa using h
  have hunion {V W : Set Y} (hV : good V) (hW : good W) : good (V ∪ W) := by
    obtain ⟨C,hC⟩ := hV
    obtain ⟨B,hB⟩ := hW
    have hm : μ.restrict (V ∪ W) ≤ μ.restrict V + μ.restrict W := by
      refine Measure.le_iff.mpr ?_
      intro T hT
      rw [Measure.add_apply, Measure.restrict_apply hT,
        Measure.restrict_apply hT, Measure.restrict_apply hT]
      have hsub : T ∩ (V ∪ W) ⊆ (T ∩ V) ∪ (T ∩ W) := by
        intro y hy
        exact hy.2.imp (fun h => ⟨hy.1,h⟩) (fun h => ⟨hy.1,h⟩)
      exact (measure_mono hsub).trans (measure_union_le _ _)
    refine ⟨C + B, fun i => ?_⟩
    have hc : Continuous (fun y => (f i y - a i)^2) :=
      ((hf i).sub continuous_const).pow 2
    have hi (T : Set Y) : Integrable (fun y => (f i y - a i)^2) (μ.restrict T) :=
      integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    rw [add_mul]
    calc
      _ ≤ ∫ y, (f i y - a i)^2 ∂(μ.restrict V + μ.restrict W) :=
        integral_mono_measure hm (ae_of_all _ fun y => sq_nonneg (f i y - a i))
          ((hi V).add_measure (hi W))
      _ = (∫ y in V, (f i y - a i)^2 ∂μ) +
          (∫ y in W, (f i y - a i)^2 ∂μ) := integral_add_measure (hi V) (hi W)
      _ ≤ C * E i + B * E i := add_le_add (hC i) (hB i)
  let W (x : Y) : Set Y := (hall x).choose
  have hw (x : Y) : IsOpen (W x) ∧ x ∈ W x ∧ good (W x) :=
    (hall x).choose_spec
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W (fun x => (hw x).1)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,(hw x).2.1⟩)
  have hfin (s : Finset Y) : good (⋃ x ∈ s, W x) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⋃ x ∈ (∅ : Finset Y), W x) = ∅ by simp]
      refine ⟨0, fun i => ?_⟩
      simp
    | insert x s _ ih =>
      have he : (⋃ y ∈ insert x s, W y) = W x ∪ ⋃ y ∈ s, W y := by
        ext z
        simp [or_and_right, exists_or]
      rw [he]
      exact hunion (hw x).2.2 ih
  have heq : (⋃ x ∈ t, W x) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) ht
  have hfull := hfin t
  rw [heq] at hfull
  obtain ⟨D,hD⟩ := hfull
  refine ⟨max D 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro i hz
  have hi := hD i
  rw [Measure.restrict_univ] at hi
  exact (meanZeroSquare_le_shift (μ := μ) (hf i) hz (a i)).trans
    (hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hE i)))

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary Poincaré estimate.
   On the first half of a segment from x to y the change of variables
   x ↦ (1-t)x + ty has Jacobian at least 2⁻ᵈ. Interchanging x and y
   gives the other half. This allows convex coordinate balls in the
   local variance argument. -/
lemma contractedEnergyIntegral {n : ℕ} {B : Set (Coord n)}
    (hB : IsCompact B) (hconv : Convex ℝ B)
    {g : Coord n → ℝ} (hg : ContinuousOn g B)
    (hpos : ∀ x ∈ B, 0 ≤ g x) {y : Coord n} (hy : y ∈ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∫ x in B, g ((1 - t) • x + t • y) ∂(chartLebesgue n)) ≤
      (∫ x in B, g x ∂(chartLebesgue n)) /
        ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n)) := by
  let μ := chartLebesgue n
  let F : Coord n → Coord n := fun x => (1 - t) • x + t • y
  let L : Coord n →L[ℝ] Coord n := (1 - t) • ContinuousLinearMap.id ℝ (Coord n)
  let D : Coord n → Coord n →L[ℝ] Coord n := fun _ => L
  have ht' : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
  have hp : (0 : ℝ) < 1 / 2 := by linarith
  have hpt : 0 < 1 - t := hp.trans_le ht'
  have hmap : Set.MapsTo F B B := by
    intro x hx
    exact hconv hx hy hpt.le ht.1 (by ring)
  have hinj : Set.InjOn F B := by
    intro x _ z _ he
    change (1 - t) • x + t • y = (1 - t) • z + t • y at he
    exact smul_right_injective _ hpt.ne' (add_right_cancel he)
  have hder : ∀ x ∈ B, HasFDerivWithinAt F (D x) B x := by
    intro x _
    exact (L.hasFDerivAt.add_const (t • y)).hasFDerivWithinAt
  have hdet : L.det = (1 - t) ^ Module.finrank ℝ (Coord n) := by
    change LinearMap.det ((1 - t) • (LinearMap.id : Coord n →ₗ[ℝ] Coord n)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hbound : (1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n) ≤ |L.det| := by
    rw [hdet, abs_of_nonneg (pow_nonneg hpt.le _)]
    exact pow_le_pow_left₀ hp.le ht' _
  have hn : 0 ≤ ∫ x in B, g (F x) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    exact hpos _ (hmap hx)
  apply (le_div_iff₀ (pow_pos hp _)).2
  rw [mul_comm]
  calc
    _ ≤ |L.det| * (∫ x in B, g (F x) ∂μ) :=
      mul_le_mul_of_nonneg_right hbound hn
    _ = ∫ z in F '' B, g z ∂μ := by
      rw [integral_image_eq_integral_abs_det_fderiv_smul μ hB.measurableSet hder hinj g]
      simp only [D, smul_eq_mul, integral_const_mul]
    _ ≤ ∫ z in B, g z ∂μ := by
      apply integral_mono_measure (Measure.restrict_mono hmap.image_subset (le_refl μ))
      · filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
        exact hpos z hz
      · exact hg.integrableOn_compact hB

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, local Poincaré argument.
   Integrate along the half segment from x to the midpoint. The square
   of the directional derivative is bounded by the energy density g.
   Young's inequality gives the estimate even for a constant segment. -/
lemma halfSegmentSquaredDeviation {n : ℕ} {B : Set (Coord n)}
    (hconv : Convex ℝ B) {f g : Coord n → ℝ}
    (hf : ∀ z ∈ B, DifferentiableAt ℝ f z)
    (hdf : ContinuousOn (fderiv ℝ f) B) (hg : ContinuousOn g B)
    {x y : Coord n} (hx : x ∈ B) (hy : y ∈ B)
    (hbound : ∀ z ∈ B, (fderiv ℝ f z (y - x))^2 ≤ g z) :
    (f ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) - f x)^2 ≤
      ∫ t in Set.Icc (0 : ℝ) (1 / 2), g ((1 - t) • x + t • y) := by
  let p : ℝ → Coord n := fun t => (1 - t) • x + t • y
  let d : ℝ → ℝ := fun t => fderiv ℝ f (p t) (y - x)
  let I := Set.Icc (0 : ℝ) (1 / 2)
  let a := f (p (1 / 2)) - f x
  have hp : (0 : ℝ) ≤ 1 / 2 := by linarith
  have hmap : Set.MapsTo p I B := by
    intro t ht
    exact hconv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hpath (t : ℝ) : HasDerivAt p (y - x) t := by
    have h := (((hasDerivAt_id' t).const_sub (1 : ℝ)).smul_const x).add
      ((hasDerivAt_id' t).smul_const y)
    rw [show y - x = (-(1 : ℝ)) • x + (1 : ℝ) • y by
      simp only [neg_smul, one_smul, sub_eq_add_neg, add_comm]]
    exact h
  have hc : Continuous p := continuous_iff_continuousAt.mpr
    (fun t => (hpath t).continuousAt)
  have hd : ContinuousOn d I :=
    (hdf.comp hc.continuousOn hmap).clm_apply continuousOn_const
  have hgc : ContinuousOn (fun t => g (p t)) I :=
    hg.comp hc.continuousOn hmap
  have hdi : IntegrableOn d I := hd.integrableOn_compact isCompact_Icc
  have hgi : IntegrableOn (fun t => g (p t)) I :=
    hgc.integrableOn_compact isCompact_Icc
  have hdu : ContinuousOn d (Set.uIcc (0 : ℝ) (1 / 2)) := by
    rw [Set.uIcc_of_le hp]
    exact hd
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (f ∘ p) (d t) t := by
    rw [Set.uIcc_of_le hp]
    intro t ht
    exact (hf _ (hmap ht)).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hfund : (∫ t in I, d t) = a := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hdu.intervalIntegrable (μ := volume))
    rw [intervalIntegral.integral_of_le hp] at h
    have hzero : p 0 = x := by simp [p]
    change (∫ t in Set.Icc (0 : ℝ) (1 / 2), d t) = a
    rw [integral_Icc_eq_integral_Ioc, h]
    simp only [Function.comp_apply, hzero, a]
  have hconst : (∫ _t in I, a^2) = (1 / 2 : ℝ) * a^2 := by
    rw [integral_const, smul_eq_mul]
    change (volume.restrict I Set.univ).toReal * a^2 = _
    rw [Measure.restrict_apply_univ]
    simp only [I, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp]
  have hci : Integrable (fun _t : ℝ => a^2) (volume.restrict I) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hi : (∫ t in I, (2 * a) * d t) ≤ ∫ t in I, a^2 + g (p t) := by
    apply integral_mono_ae (hdi.const_mul (2 * a)) (hci.add hgi)
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    change 2 * a * d t ≤ a^2 + g (p t)
    have hb : (d t)^2 ≤ g (p t) := hbound _ (hmap ht)
    nlinarith only [hb, sq_nonneg (a - d t)]
  rw [integral_const_mul, hfund, integral_add hci hgi, hconst] at hi
  change a^2 ≤ ∫ t in I, g (p t)
  nlinarith only [hi, sq_nonneg a]

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. Integrate the half-segment estimate over its moving endpoint.
   Fubini and the contraction Jacobian give a uniform bound for every
   fixed endpoint, including coincident endpoints. -/
lemma midpointSquaredIntegral {n : ℕ} {B : Set (Coord n)}
    (hB : IsCompact B) (hconv : Convex ℝ B)
    {f g : Coord n → ℝ}
    (hf : ∀ z ∈ B, DifferentiableAt ℝ f z)
    (hdf : ContinuousOn (fderiv ℝ f) B) (hg : ContinuousOn g B)
    (hpos : ∀ z ∈ B, 0 ≤ g z)
    {y : Coord n} (hy : y ∈ B)
    (hbound : ∀ x ∈ B, ∀ z ∈ B, (fderiv ℝ f z (y - x))^2 ≤ g z) :
    (∫ x in B, (f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - f x)^2
      ∂(chartLebesgue n)) ≤
      (1 / 2 : ℝ) * ((∫ z in B, g z ∂(chartLebesgue n)) /
        ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n))) := by
  let I := Set.Icc (0 : ℝ) (1 / 2)
  let μ := (chartLebesgue n).restrict B
  let ν := (volume : Measure ℝ).restrict I
  let P : Coord n × ℝ → Coord n := fun q =>
    (1 - q.2) • q.1 + q.2 • y
  let H : Coord n → ℝ → ℝ := fun x t => g (P (x,t))
  let M : Coord n → Coord n := fun x =>
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  let A := (∫ z in B, g z ∂(chartLebesgue n)) /
    ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n))
  have hp : (0 : ℝ) ≤ 1 / 2 := by linarith
  have hI : IsCompact I := isCompact_Icc
  letI : IsFiniteMeasure μ := ⟨by
    change (chartLebesgue n).restrict B Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hB.measure_lt_top⟩
  letI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict I Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hI.measure_lt_top⟩
  have hP : Continuous P :=
    ((continuous_const.sub continuous_snd).smul continuous_fst).add
      (continuous_snd.smul continuous_const)
  have hmap : Set.MapsTo P (B ×ˢ I) B := by
    intro q hq
    have ht : q.2 ∈ Set.Icc (0 : ℝ) (1 / 2) := hq.2
    exact hconv hq.1 hy (by linarith [ht.2]) ht.1 (by ring)
  have hH : ContinuousOn (Function.uncurry H) (B ×ˢ I) :=
    hg.comp hP.continuousOn hmap
  have hHi : Integrable (Function.uncurry H) (μ.prod ν) := by
    have hj : IntegrableOn (Function.uncurry H) (B ×ˢ I)
        ((chartLebesgue n).prod (volume : Measure ℝ)) :=
      hH.integrableOn_compact (hB.prod hI)
    simpa only [μ, ν, IntegrableOn, Measure.prod_restrict] using hj
  have hleft : Integrable (fun x => ∫ t, H x t ∂ν) μ := by
    first | exact hHi.integral_prod_left | exact hHi.integral_prod_right
  have hright : Integrable (fun t => ∫ x, H x t ∂μ) ν := by
    first | exact hHi.integral_prod_right | exact hHi.integral_prod_left
  have hswap : (∫ x, ∫ t, H x t ∂ν ∂μ) =
      ∫ t, ∫ x, H x t ∂μ ∂ν := by
    exact integral_integral_swap hHi
  have hfc : ContinuousOn f B := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have hM : Continuous M := by
    have hs : Continuous (fun _ : Coord n => (1 / 2 : ℝ)) := continuous_const
    have hv : Continuous (fun _ : Coord n => (1 / 2 : ℝ) • y) := continuous_const
    have hid : Continuous (fun x : Coord n => x) := continuous_id
    exact (hs.smul hid).add hv
  have hMmap : Set.MapsTo M B B := by
    intro x hx
    exact hconv hx hy hp hp (by ring)
  have hfi : Integrable (fun x => (f (M x) - f x)^2) μ := by
    have hc : ContinuousOn (fun x => (f (M x) - f x)^2) B :=
      ((hfc.comp hM.continuousOn hMmap).sub hfc).pow 2
    exact hc.integrableOn_compact hB
  have hmass : (∫ _t : ℝ, A ∂ν) = (1 / 2 : ℝ) * A := by
    rw [integral_const, smul_eq_mul]
    change (volume.restrict I Set.univ).toReal * A = _
    rw [Measure.restrict_apply_univ]
    simp only [I, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp]
  change (∫ x, (f (M x) - f x)^2 ∂μ) ≤ (1 / 2 : ℝ) * A
  calc
    _ ≤ ∫ x, ∫ t, H x t ∂ν ∂μ := by
      apply integral_mono_ae hfi hleft
      filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
      have h := halfSegmentSquaredDeviation hconv hf hdf hg hx hy (hbound x hx)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h
      exact h
    _ = ∫ t, ∫ x, H x t ∂μ ∂ν := hswap
    _ ≤ ∫ _t : ℝ, A ∂ν := by
      apply integral_mono_ae hright (integrable_const A)
      filter_upwards [ae_restrict_mem hI.measurableSet] with t ht
      exact contractedEnergyIntegral hB hconv hg hpos hy ht
    _ = (1 / 2 : ℝ) * A := hmass

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, local Poincaré argument.
   Average the two half-segment estimates over pairs of points. Fubini
   supplies an endpoint whose squared error is bounded by the average.
   Its function value serves as a local centre in globalSquaredEstimate.
   A set of zero chart measure needs no choice of endpoint. -/
set_option maxHeartbeats 2400000

lemma convexChartSquaredDeviation {n : ℕ} {B : Set (Coord n)}
    (hB : IsCompact B) (hconv : Convex ℝ B)
    {f g : Coord n → ℝ}
    (hf : ∀ z ∈ B, DifferentiableAt ℝ f z)
    (hdf : ContinuousOn (fderiv ℝ f) B) (hg : ContinuousOn g B)
    (hpos : ∀ z ∈ B, 0 ≤ g z)
    (hbound : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      (fderiv ℝ f z (y - x))^2 ≤ g z) :
    ∃ a : ℝ, (∫ x in B, (f x - a)^2 ∂(chartLebesgue n)) ≤
      2 * ((∫ z in B, g z ∂(chartLebesgue n)) /
        ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n))) := by
  let μ := (chartLebesgue n).restrict B
  letI : IsFiniteMeasure μ := ⟨by
    change (chartLebesgue n).restrict B Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hB.measure_lt_top⟩
  change ∃ a : ℝ, (∫ x, (f x - a)^2 ∂μ) ≤
    2 * ((∫ z, g z ∂μ) / ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n)))
  by_cases hμ : μ = 0
  · refine ⟨0,?_⟩
    rw [hμ]
    simp
  letI : NeZero μ := ⟨hμ⟩
  let A := (1 / 2 : ℝ) * ((∫ z, g z ∂μ) /
    ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n)))
  let M : Coord n × Coord n → Coord n := fun p =>
    (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2
  let F : Coord n → Coord n → ℝ := fun x y => (f (M (x,y)) - f x)^2
  let r : Coord n → ℝ := fun x => ∫ y, F x y ∂μ
  have hp : (0 : ℝ) ≤ 1 / 2 := by linarith
  have hb : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem hB.measurableSet
  have hfc : ContinuousOn f B := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have hM : Continuous M := by
    have hc : Continuous (fun _ : Coord n × Coord n => (1 / 2 : ℝ)) :=
      continuous_const
    exact (hc.smul continuous_fst).add (hc.smul continuous_snd)
  have hmap : Set.MapsTo M (B ×ˢ B) B := by
    intro p h
    exact hconv h.1 h.2 hp hp (by ring)
  have hfst : Set.MapsTo (Prod.fst : Coord n × Coord n → Coord n) (B ×ˢ B) B :=
    fun _ h => h.1
  have hF : ContinuousOn (Function.uncurry F) (B ×ˢ B) :=
    ((hfc.comp hM.continuousOn hmap).sub
      (hfc.comp continuous_fst.continuousOn hfst)).pow 2
  have hFi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hj : IntegrableOn (Function.uncurry F) (B ×ˢ B)
        ((chartLebesgue n).prod (chartLebesgue n)) :=
      hF.integrableOn_compact (hB.prod hB)
    simpa only [μ, IntegrableOn, Measure.prod_restrict] using hj
  have hr : Integrable r μ := by
    first | exact hFi.integral_prod_left | exact hFi.integral_prod_right
  have hc : Integrable (fun y => ∫ x, F x y ∂μ) μ := by
    first | exact hFi.integral_prod_right | exact hFi.integral_prod_left
  have hcol (y : Coord n) (hy : y ∈ B) : (∫ x, F x y ∂μ) ≤ A := by
    exact midpointSquaredIntegral hB hconv hf hdf hg hpos hy
      (fun x hx => hbound x hx y hy)
  have havg : (∫ x, r x ∂μ) ≤ ∫ _x : Coord n, A ∂μ := by
    calc
      _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hFi
      _ ≤ ∫ _x : Coord n, A ∂μ := by
        apply integral_mono_ae hc (integrable_const A)
        filter_upwards [hb] with y hy
        exact hcol y hy
  have hsmall : ∃ y ∈ B, r y ≤ A := by
    by_contra hex
    have hlt (x : Coord n) (hx : x ∈ B) : A < r x :=
      lt_of_not_ge (fun h => hex ⟨x,hx,h⟩)
    have hn : 0 ≤ᵐ[μ] (fun x => r x - A) := by
      filter_upwards [hb] with x hx
      exact sub_nonneg.mpr (hlt x hx).le
    have hi : Integrable (fun x => r x - A) μ := hr.sub (integrable_const A)
    have hz : (∫ x, r x - A ∂μ) = 0 := by
      apply le_antisymm _ (integral_nonneg_of_ae hn)
      rw [integral_sub hr (integrable_const A)]
      exact sub_nonpos.mpr havg
    have he : ∀ᵐ x ∂μ, r x - A = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
    obtain ⟨x,hx,heq⟩ := (hb.and he).exists
    exact (sub_pos.mpr (hlt x hx)).ne' heq
  obtain ⟨y,hy,hry⟩ := hsmall
  refine ⟨f y,?_⟩
  have hxy : Continuous (fun x : Coord n => (x,y)) :=
    continuous_id.prodMk continuous_const
  have hyx : Continuous (fun x : Coord n => (y,x)) :=
    continuous_const.prodMk continuous_id
  have hxyB : Set.MapsTo (fun x : Coord n => (x,y)) B (B ×ˢ B) :=
    fun _ hx => ⟨hx,hy⟩
  have hyxB : Set.MapsTo (fun x : Coord n => (y,x)) B (B ×ˢ B) :=
    fun _ hx => ⟨hy,hx⟩
  have hi₁ : Integrable (fun x => F x y) μ := by
    have h := hF.comp (hxy.continuousOn (s := B)) hxyB
    change ContinuousOn (fun x => F x y) B at h
    exact h.integrableOn_compact hB
  have hi₂ : Integrable (fun x => F y x) μ := by
    have h := hF.comp (hyx.continuousOn (s := B)) hyxB
    change ContinuousOn (fun x => F y x) B at h
    exact h.integrableOn_compact hB
  have hi₃ : Integrable (fun x => (f x - f y)^2) μ := by
    have h : ContinuousOn (fun x => (f x - f y)^2) B :=
      (hfc.sub continuousOn_const).pow 2
    exact h.integrableOn_compact hB
  calc
    _ ≤ ∫ x, 2 * F x y + 2 * F y x ∂μ := by
      apply integral_mono hi₃ ((hi₁.const_mul 2).add (hi₂.const_mul 2))
      intro x
      have hm : M (y,x) = M (x,y) := by
        dsimp only [M]
        rw [add_comm]
      change (f x - f y)^2 ≤
        2 * (f (M (x,y)) - f x)^2 + 2 * (f (M (y,x)) - f y)^2
      rw [hm]
      nlinarith only [sq_nonneg (2 * f (M (x,y)) - f x - f y)]
    _ = 2 * (∫ x, F x y ∂μ) + 2 * r y := by
      rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * A + 2 * A := by
      linarith only [hcol y hy, hry]
    _ = 2 * ((∫ z, g z ∂μ) /
        ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n))) := by
      dsimp only [A]
      ring

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) 1 Y] [CompactSpace Y] [T2Space Y]

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary Poincaré
   argument. Compare integrals on a compact coordinate set using the
   actual density of ωⁿ/n! and the injectivity of the parametrization. -/
lemma compactPatchIntegralComparison {ω : Forms n Y} (hω : Kahler ω)
    (c : Patch n Y) {B : Set (Coord n)} (hB : IsCompact B)
    (hs : B ⊆ c.dom) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (hρ : ∀ z ∈ B, L ≤ symplecticDensity (ω c z) ∧
      symplecticDensity (ω c z) ≤ H)
    {u : Y → ℝ} (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) :
    L * (∫ z in B, u (c.param z) ∂(chartLebesgue n)) ≤
      (∫ x in c.param '' B, u x ∂(kahlerVolume ω)) ∧
    (∫ x in c.param '' B, u x ∂(kahlerVolume ω)) ≤
      H * (∫ z in B, u (c.param z) ∂(chartLebesgue n)) := by
  let ν := (chartLebesgue n).restrict B
  let τ := Measure.map c.param ν
  let η := (kahlerVolume ω).restrict (c.param '' B)
  letI : IsFiniteMeasure (kahlerVolume ω) := volume_finite hω
  have hc : ContinuousOn c.param B := fun z hz =>
    (c.hol z (hs hz)).continuousAt.continuousWithinAt
  have hm : AEMeasurable c.param ν := hc.aemeasurable hB.measurableSet
  have hImg : MeasurableSet (c.param '' B) :=
    (hB.image_of_continuousOn hc).measurableSet
  obtain ⟨r,hr⟩ := c.inverse
  have hvol (S : Set Y) (hS : MeasurableSet S) :
      η S = ∫⁻ z in B ∩ c.param ⁻¹' S,
        ENNReal.ofReal (symplecticDensity (ω c z)) ∂(chartLebesgue n) := by
    have he : c.dom ∩ c.param ⁻¹' (S ∩ c.param '' B) =
        B ∩ c.param ⁻¹' S := by
      ext w
      constructor
      · intro hw
        obtain ⟨v,hv,heq⟩ := hw.2.2
        have hvw : v = w := (hr v (hs hv)).1.symm.trans
          ((congrArg r heq).trans (hr w hw.1).1)
        exact ⟨hvw ▸ hv,hw.2.1⟩
      · intro hw
        exact ⟨hs hw.1,hw.2,⟨w,hw.1,rfl⟩⟩
    dsimp only [η]
    rw [Measure.restrict_apply hS,
      volume_in_chart hω c (hS.inter hImg)
        (Set.inter_subset_right.trans (Set.image_mono hs)), he]
  have hpush (S : Set Y) (hS : MeasurableSet S) :
      τ S = (chartLebesgue n).restrict (B ∩ c.param ⁻¹' S) Set.univ := by
    dsimp only [τ, ν]
    rw [Measure.map_apply_of_aemeasurable hm hS,
      Measure.restrict_apply' hB.measurableSet, Measure.restrict_apply_univ,
      Set.inter_comm]
  have hmem (S : Set Y) : ∀ᵐ z ∂(chartLebesgue n).restrict (B ∩ c.param ⁻¹' S),
      z ∈ B := by
    exact ae_mono (Measure.restrict_mono Set.inter_subset_left
      (le_refl (chartLebesgue n))) (ae_restrict_mem hB.measurableSet)
  have hlo : ENNReal.ofReal L • τ ≤ η := by
    refine Measure.le_iff.mpr ?_
    intro S hS
    rw [Measure.smul_apply, smul_eq_mul, hpush S hS, ← lintegral_const,
      hvol S hS]
    apply lintegral_mono_ae
    filter_upwards [hmem S] with z hz
    exact ENNReal.ofReal_le_ofReal (hρ z hz).1
  have hhi : η ≤ ENNReal.ofReal H • τ := by
    refine Measure.le_iff.mpr ?_
    intro S hS
    rw [Measure.smul_apply, smul_eq_mul, hpush S hS, ← lintegral_const,
      hvol S hS]
    apply lintegral_mono_ae
    filter_upwards [hmem S] with z hz
    exact ENNReal.ofReal_le_ofReal (hρ z hz).2
  letI : IsFiniteMeasure (ENNReal.ofReal H • τ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, hpush Set.univ MeasurableSet.univ,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB.measure_lt_top)⟩
  have hi (σ : Measure Y) [IsFiniteMeasure σ] : Integrable u σ :=
    integrableOn_univ.mp (hu.continuousOn.integrableOn_compact isCompact_univ)
  have hmap : (∫ x, u x ∂τ) = ∫ z, u (c.param z) ∂ν :=
    integral_map hm hu.aestronglyMeasurable
  have ha := integral_mono_measure hlo (ae_of_all _ hn) (hi η)
  have hb := integral_mono_measure hhi (ae_of_all _ hn)
    (hi (ENNReal.ofReal H • τ))
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hL.le, hmap] at ha
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hH, hmap] at hb
  exact ⟨ha,hb⟩

/- The local variance bound now uses the global energy integral. The
   directional estimate will be applied to the squared gradient through
   the metric Cauchy–Schwarz inequality on the compact coordinate ball. -/
lemma kahlerChartSquaredDeviation {ω : Forms n Y} (hω : Kahler ω)
    (c : Patch n Y) {B : Set (Coord n)} (hB : IsCompact B)
    (hconv : Convex ℝ B) (hs : B ⊆ c.dom)
    {L H R : ℝ} (hL : 0 < L) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hρ : ∀ z ∈ B, L ≤ symplecticDensity (ω c z) ∧
      symplecticDensity (ω c z) ≤ H)
    {f e : Y → ℝ} (hf : Continuous f) (he : Continuous e)
    (hen : ∀ x, 0 ≤ e x)
    (hd : ∀ z ∈ B, DifferentiableAt ℝ (f ∘ c.param) z)
    (hdf : ContinuousOn (fderiv ℝ (f ∘ c.param)) B)
    (hbound : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      (fderiv ℝ (f ∘ c.param) z (y - x))^2 ≤ R * e (c.param z)) :
    ∃ a : ℝ, (∫ y in c.param '' B, (f y - a)^2 ∂(kahlerVolume ω)) ≤
      (H * (2 * ((R / L) / ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n))))) *
        (∫ y, e y ∂(kahlerVolume ω)) := by
  letI : IsFiniteMeasure (kahlerVolume ω) := volume_finite hω
  have hc : ContinuousOn c.param B := fun z hz =>
    (c.hol z (hs hz)).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun z => R * e (c.param z)) B :=
    continuousOn_const.mul (he.comp_continuousOn hc)
  obtain ⟨a,ha⟩ := convexChartSquaredDeviation hB hconv hd hdf hg
    (fun z _ => mul_nonneg hR (hen (c.param z))) hbound
  refine ⟨a,?_⟩
  have hu : Continuous (fun y => (f y - a)^2) :=
    (hf.sub continuous_const).pow 2
  have hupper := (compactPatchIntegralComparison hω c hB hs hL hH hρ hu
    (fun y => sq_nonneg (f y - a))).2
  have hlower := (compactPatchIntegralComparison hω c hB hs hL hH hρ he hen).1
  have hei : Integrable e (kahlerVolume ω) :=
    integrableOn_univ.mp (he.continuousOn.integrableOn_compact isCompact_univ)
  have htotal : (∫ y in c.param '' B, e y ∂(kahlerVolume ω)) ≤
      ∫ y, e y ∂(kahlerVolume ω) :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ hen) hei
  have henergy : (∫ z in B, e (c.param z) ∂(chartLebesgue n)) ≤
      (∫ y, e y ∂(kahlerVolume ω)) / L := by
    apply (le_div_iff₀ hL).2
    rw [mul_comm]
    exact hlower.trans htotal
  have htwo : (0 : ℝ) ≤ 2 := by linarith
  have hp : 0 ≤ (1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n) :=
    pow_nonneg (by linarith) _
  rw [integral_const_mul] at ha
  calc
    _ ≤ H * (∫ z in B, (f (c.param z) - a)^2 ∂(chartLebesgue n)) := hupper
    _ ≤ H * (2 * ((R * (∫ z in B, e (c.param z) ∂(chartLebesgue n))) /
        ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n)))) :=
      mul_le_mul_of_nonneg_left ha hH
    _ ≤ H * (2 * ((R * ((∫ y, e y ∂(kahlerVolume ω)) / L)) /
        ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left henergy hR) hp)
        htwo) hH
    _ = (H * (2 * ((R / L) / ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n))))) *
        (∫ y, e y ∂(kahlerVolume ω)) := by ring

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open scoped Manifold Matrix
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

variable {n : ℕ}

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. In the real coordinate frame the gradient solves
   ω(v,w) = df(-Jw), since g(v,w) = ω(v,Jw). The inverse matrix
   formula also specifies the gradient at points where df vanishes. -/
def kahlerGradientIn (A : Bilinear n) (ℓ : Coord n →L[ℝ] ℝ) : Coord n :=
  (realFrame n).equivFun.symm ((formMatrix A)⁻¹ *ᵥ
    (fun i => ℓ (-(Complex.I • realFrame n i))))

private lemma frameExpansion (ℓ : Coord n →L[ℝ] ℝ) (v : Coord n) :
    ℓ v = ∑ i, (realFrame n).repr v i * ℓ (realFrame n i) := by
  let b := realFrame n
  calc
    ℓ v = ℓ (∑ i, b.repr v i • b i) := congrArg ℓ (b.sum_repr v).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, b]

lemma kahlerGradientIn_spec {A : Bilinear n}
    (hp : ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v))
    (ℓ : Coord n →L[ℝ] ℝ) :
    0 < symplecticDensity A ∧
    ∀ w, A (kahlerGradientIn A ℓ) (Complex.I • w) = ℓ w := by
  let b := realFrame n
  let D : Coord n →ₗ[ℝ] Coord n :=
    b.equivFun.symm.toLinearMap.comp
      (LinearMap.pi fun i => (A.flip (b i)).toLinearMap)
  have hD (v : Coord n) (i : Fin n × Bool) : b.repr (D v) i = A v (b i) := by
    change b.equivFun (b.equivFun.symm (fun j => A v (b j))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hi : Function.Injective D := by
    intro v w hvw
    have hz : D (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have ha (i : Fin n × Bool) : A (v - w) (b i) = 0 := by
      rw [← hD, hz, map_zero] <;> rfl
    by_contra hne
    have h := hp (v - w) (sub_ne_zero.mpr hne)
    rw [frameExpansion (A (v - w)) (Complex.I • (v - w))] at h
    have ha' (i : Fin n × Bool) : A (v - w) (realFrame n i) = 0 := ha i
    simp only [ha', mul_zero, Finset.sum_const_zero, lt_self_iff_false] at h
  have hs : Function.Surjective D := by
    rw [← LinearMap.injective_iff_surjective]
    exact hi
  let e := LinearEquiv.ofBijective D ⟨hi,hs⟩
  have hinv : e.symm.toLinearMap.comp D = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply v
  have hm : formMatrix A = LinearMap.toMatrix b b D := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact (hD (b j) i).symm
  have hdet : (formMatrix A).det ≠ 0 := by
    rw [hm, LinearMap.det_toMatrix]
    intro hz
    have hd : LinearMap.det e.symm.toLinearMap * LinearMap.det D = 1 := by
      rw [← LinearMap.det_comp, hinv, LinearMap.det_id]
    rw [hz, mul_zero] at hd
    exact zero_ne_one hd
  refine ⟨Real.sqrt_pos.mpr (abs_pos.mpr hdet),?_⟩
  let v := kahlerGradientIn A ℓ
  let q : Fin n × Bool → ℝ := fun i => ℓ (-(Complex.I • b i))
  have hv : b.equivFun v = (formMatrix A)⁻¹ *ᵥ q := by
    change b.equivFun (b.equivFun.symm ((formMatrix A)⁻¹ *ᵥ q)) = _
    exact b.equivFun.apply_symm_apply _
  have hsolve : formMatrix A *ᵥ b.equivFun v = q := by
    rw [hv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hcoef (i : Fin n × Bool) : A v (b i) = q i := by
    calc
      A v (b i) = ∑ j, b.repr v j * A (b j) (b i) :=
        frameExpansion (A.flip (b i)) v
      _ = (formMatrix A *ᵥ b.equivFun v) i := by
        change _ = ∑ j, A (b j) (b i) * b.repr v j
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = q i := congrFun hsolve i
  let J : Coord n →L[ℝ] Coord n :=
    (Complex.I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ
  have heq (x : Coord n) : A v x = (ℓ.comp (-J)) x := by
    rw [frameExpansion (A v) x, frameExpansion (ℓ.comp (-J)) x]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun a : ℝ => b.repr x i * a) (hcoef i)
  intro w
  change A v (Complex.I • w) = ℓ w
  rw [heq]
  change ℓ (-(Complex.I • (Complex.I • w))) = ℓ w
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/- The directional estimate used in kahlerChartSquaredDeviation is the
   metric Cauchy–Schwarz inequality. The zero direction is handled before
   multiplying by its squared length. -/
lemma kahlerDifferential_sq_le {D : Set (Coord n)} {A : Coord n → Bilinear n}
    (hA : LocalKahler D A) {z : Coord n} (hz : z ∈ D)
    (ℓ : Coord n →L[ℝ] ℝ) (w : Coord n) :
    (ℓ w)^2 ≤ A z w (Complex.I • w) *
      A z (kahlerGradientIn (A z) ℓ) (Complex.I • kahlerGradientIn (A z) ℓ) := by
  obtain ⟨halt,hJ,hpos,_⟩ := hA.2.2 z hz
  let v := kahlerGradientIn (A z) ℓ
  have hs (u t : Coord n) :
      A z u (Complex.I • t) = A z t (Complex.I • u) := by
    have h := halt (u + Complex.I • t)
    simp only [map_add, ContinuousLinearMap.add_apply, halt, zero_add, add_zero] at h
    have h' := hJ t (Complex.I • u)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h'
    linarith only [h,h']
  have hn (u : Coord n) : 0 ≤ A z u (Complex.I • u) := by
    by_cases hu : u = 0
    · rw [hu, map_zero]
      exact le_rfl
    · exact (hpos u hu).le
  by_cases hw : w = 0
  · simp only [hw, map_zero, ContinuousLinearMap.zero_apply, pow_two, zero_mul, le_refl]
  have hspec : A z v (Complex.I • w) = ℓ w :=
    (kahlerGradientIn_spec hpos ℓ).2 w
  have hquad (a b : ℝ) :
      0 ≤ a^2 * A z v (Complex.I • v) -
        2 * a * b * A z v (Complex.I • w) + b^2 * A z w (Complex.I • w) := by
    have h := hn (a • v - b • w)
    rw [smul_sub, smul_comm Complex.I a, smul_comm Complex.I b] at h
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at h
    rw [hs w v] at h
    linarith only [h]
  change (ℓ w)^2 ≤ A z w (Complex.I • w) * A z v (Complex.I • v)
  rw [← hspec]
  apply le_of_mul_le_mul_left _ (hpos w hw)
  linarith only [hquad (A z w (Complex.I • w)) (A z v (Complex.I • w))]

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology Matrix
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. The smooth scalar core is defined using all holomorphic
   parametrizations, with real differentiability of every order. -/
open scoped ContDiff in
def smoothPoissonScalars (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] : Submodule ℝ (Y → ℝ) where
  carrier := {f | Continuous f ∧ ∀ (c : Patch n Y) (z : Coord n),
    z ∈ c.dom → ContDiffAt ℝ ∞ (f ∘ c.param) z}
  zero_mem' := by
    refine ⟨continuous_const,?_⟩
    intro c z _
    exact contDiffAt_const
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_⟩
    intro c z hz
    exact (hf.2 c z hz).add (hg.2 c z hz)
  smul_mem' := by
    intro a f hf
    refine ⟨?_,?_⟩
    · change Continuous (fun x => a * f x)
      exact continuous_const.mul hf.1
    · intro c z hz
      change ContDiffAt ℝ ∞ (fun w => a * f (c.param w)) z
      exact contDiffAt_const.mul (hf.2 c z hz)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

def poissonGradientIn (ω : Forms n Y) (f : Y → ℝ)
    (c : Patch n Y) (z : Coord n) : Coord n :=
  kahlerGradientIn (ω c z) (fderiv ℝ (f ∘ c.param) z)

/- Compactness bounds the volume density from both sides and the
   squared metric length of every chord from above. All three bounds
   are independent of the scalar function. -/
private lemma compactKahlerBounds {D B : Set (Coord n)}
    {A : Coord n → Bilinear n} (hA : LocalKahler D A)
    (hB : IsCompact B) (hne : B.Nonempty) (hs : B ⊆ D) :
    ∃ L H R : ℝ, 0 < L ∧ 0 ≤ H ∧ 0 ≤ R ∧
      (∀ z ∈ B, L ≤ symplecticDensity (A z) ∧
        symplecticDensity (A z) ≤ H) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
        A z (y - x) (Complex.I • (y - x)) ≤ R := by
  have hd : Continuous (fun M : Bilinear n => (formMatrix M).det) := by
    have he (i j : Fin n × Bool) :
        Continuous (fun M : Bilinear n => formMatrix M i j) := by
      have h₀ : Continuous (fun M : Bilinear n => M) := continuous_id
      have h₁ : Continuous (fun M : Bilinear n => M (realFrame n j)) :=
        h₀.clm_apply continuous_const
      exact h₁.clm_apply continuous_const
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply continuous_finsetSum
    intro σ _
    apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro i _
    exact he _ _
  have hρ : ContinuousOn (fun z => symplecticDensity (A z)) B :=
    hd.abs.sqrt.comp_continuousOn (hA.1.continuousOn.mono hs)
  obtain ⟨z₀,hz₀,hmin⟩ := hB.exists_isMinOn hne hρ
  obtain ⟨H,hH⟩ := hB.bddAbove_image hρ
  have hL : 0 < symplecticDensity (A z₀) :=
    (kahlerGradientIn_spec ((hA.2.2 z₀ (hs hz₀)).2.2.1)
      (0 : Coord n →L[ℝ] ℝ)).1
  let T := B ×ˢ (B ×ˢ B)
  let w : Coord n × Coord n × Coord n → Coord n := fun p => p.2.2 - p.2.1
  let J : Coord n →L[ℝ] Coord n :=
    (Complex.I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ
  have hw : Continuous w := continuous_snd.snd.sub continuous_snd.fst
  have hm : Set.MapsTo
      (Prod.fst : Coord n × Coord n × Coord n → Coord n) T D :=
    fun _ h => hs h.1
  have hc : ContinuousOn (fun p => A p.1 (w p) (J (w p))) T := by
    have h₁ : ContinuousOn (fun p : Coord n × Coord n × Coord n => A p.1) T :=
      hA.1.continuousOn.comp continuous_fst.continuousOn hm
    exact (h₁.clm_apply hw.continuousOn).clm_apply
      (J.continuous.comp hw).continuousOn
  have hT : IsCompact T := hB.prod (hB.prod hB)
  obtain ⟨R,hR⟩ := hT.bddAbove_image hc
  refine ⟨symplecticDensity (A z₀), max H 0, max R 0, hL,
    le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro z hz
    exact ⟨hmin hz, (hH ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩
  · intro x hx y hy z hz
    exact (hR ⟨(z,x,y),⟨hz,hx,hy⟩,rfl⟩).trans (le_max_left _ _)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/- The mean-zero Poincaré inequality for the smooth scalar core.
   The function e records the squared gradient in every patch, so
   the same integral controls all chart estimates. No normalization
   of the total volume or nonvanishing of the energy is required. -/
lemma kahlerMeanZeroPoincare {ω : Forms n Y} (hω : Kahler ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ f ∈ smoothPoissonScalars n Y,
      ∀ e : Y → ℝ, Continuous e →
      (∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
        e (c.param z) = ω c z (poissonGradientIn ω f c z)
          (Complex.I • poissonGradientIn ω f c z)) →
      (∫ y, f y ∂(kahlerVolume ω)) = 0 →
      (∫ y, (f y)^2 ∂(kahlerVolume ω)) ≤
        K * (∫ y, e y ∂(kahlerVolume ω)) := by
  let P : (Y → ℝ) × (Y → ℝ) → Prop := fun p =>
    p.1 ∈ smoothPoissonScalars n Y ∧ Continuous p.2 ∧
      ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
        p.2 (c.param z) = ω c z (poissonGradientIn ω p.1 c z)
          (Complex.I • poissonGradientIn ω p.1 c z)
  let F : Subtype P → Y → ℝ := fun i => i.val.1
  let E : Subtype P → ℝ := fun i => ∫ y, i.val.2 y ∂(kahlerVolume ω)
  letI : IsFiniteMeasure (kahlerVolume ω) := volume_finite hω
  have hf (i : Subtype P) : Continuous (F i) := i.property.1.1
  have hn (i : Subtype P) (x : Y) : 0 ≤ i.val.2 x := by
    obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
    rw [i.property.2.2 c z hz]
    by_cases hv : poissonGradientIn ω i.val.1 c z = 0
    · rw [hv, map_zero]
      exact le_rfl
    · exact (((hω.1 c).2.2 z hz).2.2.1 _ hv).le
  have hE (i : Subtype P) : 0 ≤ E i := integral_nonneg (hn i)
  have hloc : ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ∃ A : ℝ, ∀ i : Subtype P, ∃ a : ℝ,
        (∫ y in U, (F i y - a)^2 ∂(kahlerVolume ω)) ≤ A * E i := by
    intro x
    obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (c.openDom.mem_nhds hz)
    let B := Metric.closedBall z r
    let U := interior (c.param '' B)
    have hB : IsCompact B := isCompact_closedBall z r
    have hconv : Convex ℝ B := convex_closedBall z r
    have hne : B.Nonempty := ⟨z,Metric.mem_closedBall_self hr.le⟩
    have hx : c.param z ∈ U := mem_interior_iff_mem_nhds.mpr
      (param_nhds c hz (Metric.closedBall_mem_nhds z hr))
    obtain ⟨L,H,R,hL,hH,hR,hρ,hmetric⟩ :=
      compactKahlerBounds (hω.1 c) hB hne hs
    refine ⟨U,isOpen_interior,hx,
      H * (2 * ((R / L) / ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n)))),?_⟩
    intro i
    have hsm (w : Coord n) (hw : w ∈ B) :=
      i.property.1.2 c w (hs hw)
    have hd (w : Coord n) (hw : w ∈ B) :
        DifferentiableAt ℝ (F i ∘ c.param) w :=
      (hsm w hw).differentiableAt (by simp)
    have hdf : ContinuousOn (fderiv ℝ (F i ∘ c.param)) B := by
      intro w hw
      exact ((hsm w hw).continuousAt_fderiv (by simp)).continuousWithinAt
    have hb : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B,
        (fderiv ℝ (F i ∘ c.param) w (v - u))^2 ≤ R * i.val.2 (c.param w) := by
      intro u hu v hv w hw
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (hmetric u hu v hv w hw) (hn i (c.param w)))
      rw [i.property.2.2 c w (hs hw)]
      exact kahlerDifferential_sq_le (hω.1 c) (hs hw)
        (fderiv ℝ (F i ∘ c.param) w) (v - u)
    obtain ⟨a,ha⟩ := kahlerChartSquaredDeviation hω c hB hconv hs
      hL hH hR hρ (hf i) i.property.2.1 (hn i) hd hdf hb
    refine ⟨a,le_trans ?_ ha⟩
    have hc : Continuous (fun y => (F i y - a)^2) :=
      ((hf i).sub continuous_const).pow 2
    have hi : Integrable (fun y => (F i y - a)^2)
        ((kahlerVolume ω).restrict (c.param '' B)) :=
      integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    exact integral_mono_measure
      (Measure.restrict_mono (show U ⊆ c.param '' B from interior_subset)
        (le_refl (kahlerVolume ω)))
      (ae_of_all _ fun y => sq_nonneg (F i y - a)) hi
  obtain ⟨K,hK,hglobal⟩ := globalSquaredEstimate hω F E hf hE hloc
  refine ⟨K,hK,?_⟩
  intro f hfs e he heq hz
  let i : Subtype P := ⟨(f,e),hfs,he,heq⟩
  exact hglobal i hz

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. A real tangent field is represented in holomorphic patches
   by vectors transforming under the real derivative of a transition. -/
def PoissonFieldLaw (V : Patch n Y → Coord n → Coord n) : Prop :=
  ∀ (c d : Patch n Y) (z : Coord n) (g : Coord n → Coord n),
    z ∈ c.dom → g z ∈ d.dom → DifferentiableAt ℂ g z →
    (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) →
    fderiv ℝ g z (V c z) = V d (g z)

private lemma poissonTransitionComplex {g : Coord n → Coord n}
    {z : Coord n} (hg : DifferentiableAt ℂ g z) (v : Coord n) :
    fderiv ℝ g z (Complex.I • v) = Complex.I • fderiv ℝ g z v := by
  have h : fderiv ℝ g z = (fderiv ℂ g z).restrictScalars ℝ :=
    (hg.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h]
  change fderiv ℂ g z (Complex.I • v) = Complex.I • fderiv ℂ g z v
  exact map_smul (fderiv ℂ g z) Complex.I v

/-- The coordinate gradient is a real tangent field. Positivity makes
    the transition derivative injective and hence surjective, allowing
    the defining metric identity to be tested on every target vector. -/
lemma poissonGradient_fieldLaw {ω : Forms n Y} (hω : Kahler ω)
    {f : Y → ℝ} (hf : f ∈ smoothPoissonScalars n Y) :
    PoissonFieldLaw (poissonGradientIn ω f) := by
  intro c d z g hz hw hg he
  let T := fderiv ℝ g z
  have hT (a b : Coord n) :
      ω c z a (Complex.I • b) = ω d (g z) (T a) (Complex.I • T b) := by
    rw [hω.2 c d z g hz hw hg he a (Complex.I • b),
      poissonTransitionComplex hg] <;> rfl
  have hp := ((hω.1 c).2.2 z hz).2.2.1
  have hq := ((hω.1 d).2.2 (g z) hw).2.2.1
  have hi : Function.Injective T.toLinearMap := by
    intro a b hab
    change T a = T b at hab
    by_contra hne
    have h := hp (a - b) (sub_ne_zero.mpr hne)
    rw [hT, map_sub T, hab, sub_self, map_zero] at h
    exact (lt_irrefl (0 : ℝ)) h
  have hs : Function.Surjective T := by
    change Function.Surjective T.toLinearMap
    rw [← LinearMap.injective_iff_surjective]
    exact hi
  have hd : DifferentiableAt ℝ (f ∘ d.param) (g z) :=
    (hf.2 d (g z) hw).differentiableAt (by simp)
  have ht : HasFDerivAt g T z := (hg.restrictScalars ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (f ∘ c.param)
      ((fderiv ℝ (f ∘ d.param) (g z)).comp T) z := by
    apply (hd.hasFDerivAt.comp z ht).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    exact congrArg f hx
  let u := poissonGradientIn ω f c z
  let v := poissonGradientIn ω f d (g z)
  have hu (a : Coord n) : ω c z u (Complex.I • a) =
      fderiv ℝ (f ∘ c.param) z a :=
    (kahlerGradientIn_spec hp (fderiv ℝ (f ∘ c.param) z)).2 a
  have hv (a : Coord n) : ω d (g z) v (Complex.I • a) =
      fderiv ℝ (f ∘ d.param) (g z) a :=
    (kahlerGradientIn_spec hq (fderiv ℝ (f ∘ d.param) (g z))).2 a
  have heq (a : Coord n) : ω d (g z) (T u) (Complex.I • a) =
      ω d (g z) v (Complex.I • a) := by
    obtain ⟨b,rfl⟩ := hs a
    calc
      _ = ω c z u (Complex.I • b) := (hT u b).symm
      _ = fderiv ℝ (f ∘ c.param) z b := hu b
      _ = fderiv ℝ (f ∘ d.param) (g z) (T b) := by
        rw [hcomp.fderiv] <;> rfl
      _ = _ := (hv (T b)).symm
  change T u = v
  by_contra hne
  have h := hq (T u - v) (sub_ne_zero.mpr hne)
  rw [map_sub, ContinuousLinearMap.sub_apply, heq, sub_self] at h
  exact (lt_irrefl (0 : ℝ)) h

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) 1 Y]

/-- Pointwise Riemannian pairing g(V,W) = ω(V,JW), evaluated in
    a patch through the point. The next lemma proves independence
    of this choice for compatible tangent fields. -/
def poissonMetric (ω : Forms n Y) (V W : Patch n Y → Coord n → Coord n)
    (x : Y) : ℝ :=
  let c := (patch_cover (n := n) x).choose
  let z := (patch_cover (n := n) x).choose_spec.choose
  ω c z (V c z) (Complex.I • W c z)

lemma poissonMetric_in_patch {ω : Forms n Y} (hω : Kahler ω)
    {V W : Patch n Y → Coord n → Coord n}
    (hV : PoissonFieldLaw V) (hW : PoissonFieldLaw W)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    poissonMetric ω V W (c.param z) = ω c z (V c z) (Complex.I • W c z) := by
  let d := (patch_cover (n := n) (c.param z)).choose
  let w := (patch_cover (n := n) (c.param z)).choose_spec.choose
  have hw : w ∈ d.dom ∧ d.param w = c.param z :=
    (patch_cover (n := n) (c.param z)).choose_spec.choose_spec
  obtain ⟨r,hr⟩ := d.inverse
  let g := r ∘ c.param
  have hgw : g z = w :=
    (congrArg r hw.2.symm).trans (hr w hw.1).1
  have hgz : g z ∈ d.dom := by
    rw [hgw]
    exact hw.1
  have hrz : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r (c.param z) := by
    rw [← hw.2]
    exact (hr w hw.1).2
  have hg : DifferentiableAt ℂ g z := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact hrz.comp z (c.hol z hz)
  have he : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x) := by
    have hn : c.param ⁻¹' (d.param '' d.dom) ∈ 𝓝 z :=
      (c.hol z hz).continuousAt (d.openImage.mem_nhds ⟨w,hw.1,hw.2⟩)
    filter_upwards [hn] with x hx
    obtain ⟨v,hv,hvx⟩ := hx
    have hgv : g x = v := (congrArg r hvx.symm).trans (hr v hv).1
    rw [hgv]
    exact hvx.symm
  change ω d w (V d w) (Complex.I • W d w) =
    ω c z (V c z) (Complex.I • W c z)
  rw [hω.2 c d z g hz hgz hg he, poissonTransitionComplex hg,
    hV c d z g hz hgz hg he, hW c d z g hz hgz hg he, hgw]

/-- Continuous local representatives give a continuous global
    integrand for the Dirichlet pairing and the divergence functional. -/
lemma continuous_poissonMetric {ω : Forms n Y} (hω : Kahler ω)
    {V W : Patch n Y → Coord n → Coord n}
    (hV : PoissonFieldLaw V) (hW : PoissonFieldLaw W)
    (hcV : ∀ c, ContinuousOn (V c) c.dom)
    (hcW : ∀ c, ContinuousOn (W c) c.dom) :
    Continuous (poissonMetric ω V W) := by
  have hloc (c : Patch n Y) :
      ContinuousOn (poissonMetric ω V W ∘ c.param) c.dom := by
    let J : Coord n →L[ℝ] Coord n :=
      (Complex.I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ
    have hJ : ContinuousOn (fun z => Complex.I • W c z) c.dom :=
      J.continuous.comp_continuousOn (hcW c)
    have hpair : ContinuousOn
        (fun z => ω c z (V c z) (Complex.I • W c z)) c.dom :=
      ((hω.1 c).1.continuousOn.clm_apply (hcV c)).clm_apply hJ
    exact hpair.congr (fun z hz => poissonMetric_in_patch hω hV hW c z hz)
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  intro U hU
  have hpre : c.param ⁻¹' (poissonMetric ω V W ⁻¹' U) ∈ 𝓝 z :=
    (hloc c).continuousAt (c.openDom.mem_nhds hz) hU
  change poissonMetric ω V W ⁻¹' U ∈ 𝓝 (c.param z)
  exact mem_of_superset (param_nhds c hz hpre) (Set.image_preimage_subset _ _)

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. A positive Kähler form bounds its associated map into
   the real dual from below. The empty unit sphere is harmless. -/
private lemma poissonFormLowerBound {A : Bilinear n}
    (hp : ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Coord n, δ * ‖v‖ ≤ ‖A v‖ := by
  let S := Metric.sphere (0 : Coord n) 1
  have hs : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ S, δ ≤ ‖A v‖ := by
    by_cases hne : S.Nonempty
    · have hc : IsCompact S := isCompact_sphere _ _
      obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hne A.continuous.norm.continuousOn
      have hvn : ‖v‖ = 1 := by
        change v ∈ Metric.sphere (0 : Coord n) 1 at hv
        rw [Metric.mem_sphere, dist_zero_right] at hv
        exact hv
      have hv0 : v ≠ 0 := by
        intro he
        rw [he, norm_zero] at hvn
        exact zero_ne_one hvn
      have ha : A v ≠ 0 := by
        intro he
        have h := hp v hv0
        rw [he, ContinuousLinearMap.zero_apply] at h
        exact (lt_irrefl (0 : ℝ)) h
      exact ⟨‖A v‖, norm_pos_iff.mpr ha, fun _ hw => hmin hw⟩
    · exact ⟨1,zero_lt_one,fun v hv => (hne ⟨v,hv⟩).elim⟩
  obtain ⟨δ,hδ,hlo⟩ := hs
  refine ⟨δ,hδ,?_⟩
  intro v
  by_cases hv : v = 0
  · rw [hv, norm_zero, mul_zero, map_zero, norm_zero]
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ S := by
    change ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Coord n) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have h := hlo _ hu
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hpos).mp h

/-- Continuity of the actual coordinate gradient follows by estimating
    the residual of its defining linear equation at a fixed point. -/
lemma continuousOn_poissonGradientIn {ω : Forms n Y} (hω : Kahler ω)
    {f : Y → ℝ} (hf : f ∈ smoothPoissonScalars n Y) (c : Patch n Y) :
    ContinuousOn (poissonGradientIn ω f c) c.dom := by
  let v := poissonGradientIn ω f c
  let J : Coord n →L[ℝ] Coord n :=
    (Complex.I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ
  let D : Coord n → Coord n →L[ℝ] ℝ := fun x =>
    (fderiv ℝ (f ∘ c.param) x).comp (-J)
  have hrep (x : Coord n) (hx : x ∈ c.dom) : ω c x (v x) = D x := by
    apply ContinuousLinearMap.ext
    intro w
    have h := (kahlerGradientIn_spec (((hω.1 c).2.2 x hx).2.2.1)
      (fderiv ℝ (f ∘ c.param) x)).2 (-(Complex.I • w))
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h
    exact h
  intro z hz
  obtain ⟨δ,hδ,hlo⟩ := poissonFormLowerBound (((hω.1 c).2.2 z hz).2.2.1)
  have ha : ContinuousAt (ω c) z :=
    (hω.1 c).1.continuousOn.continuousAt (c.openDom.mem_nhds hz)
  have hd : ContinuousAt D z := by
    have hdf : ContinuousAt (fderiv ℝ (f ∘ c.param)) z :=
      (hf.2 c z hz).continuousAt_fderiv (by simp)
    have hj : ContinuousAt (fun _ : Coord n => -J) z := continuousAt_const
    exact hdf.clm_comp hj
  let r : Coord n → Coord n →L[ℝ] ℝ := fun x => D x - ω c x (v z)
  have hr : ContinuousAt r z := hd.sub (ha.clm_apply continuousAt_const)
  have hr0 : r z = 0 := sub_eq_zero.mpr (hrep z hz).symm
  apply ContinuousAt.continuousWithinAt
  change Tendsto v (𝓝 z) (𝓝 (v z))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear : ∀ᶠ x in 𝓝 z, ‖ω c z - ω c x‖ < δ / 2 := by
    have aux {E : Type} [NormedAddCommGroup E] (a : Coord n → E)
        (h : ContinuousAt a z) : ∀ᶠ x in 𝓝 z, ‖a z - a x‖ < δ / 2 := by
      have ht : Tendsto a (𝓝 z) (𝓝 (a z)) := h
      filter_upwards [Metric.tendsto_nhds.mp ht (δ / 2) (half_pos hδ)] with x hx
      rw [← dist_eq_norm, dist_comm]
      exact hx
    exact aux (E := Bilinear n) (ω c) ha
  have hsmall : ∀ᶠ x in 𝓝 z, ‖r x‖ < δ / 2 * ε := by
    have hc : ContinuousAt (fun x => ‖r x‖) z := hr.norm
    have hp : ‖r z‖ < δ / 2 * ε := by
      rw [hr0, norm_zero]
      exact mul_pos (half_pos hδ) hε
    exact hc (Iio_mem_nhds hp)
  filter_upwards [c.openDom.mem_nhds hz, hnear, hsmall] with x hx hax hrx
  let w := v x - v z
  have hw : ω c x w = r x := by
    dsimp only [w, r]
    rw [map_sub, hrep x hx]
  have hdiff : ‖ω c z - ω c x‖ ≤ δ / 2 := hax.le
  have hest : δ * ‖w‖ ≤ δ / 2 * ‖w‖ + ‖r x‖ := by
    calc
      _ ≤ ‖ω c z w‖ := hlo w
      _ = ‖(ω c z - ω c x) w + r x‖ := by
        rw [← hw, ContinuousLinearMap.sub_apply, sub_add_cancel]
      _ ≤ ‖(ω c z - ω c x) w‖ + ‖r x‖ := norm_add_le _ _
      _ ≤ δ / 2 * ‖w‖ + ‖r x‖ := by
        exact add_le_add (((ω c z - ω c x).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right hdiff (norm_nonneg w))) le_rfl
  rw [dist_eq_norm]
  change ‖w‖ < ε
  apply lt_of_mul_lt_mul_left _ hδ.le
  linarith only [hest, hrx]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) 1 Y]

/-- The global squared length of a real tangent field is nonnegative,
    including at every zero of the field. -/
lemma poissonMetric_self_nonneg {ω : Forms n Y} (hω : Kahler ω)
    {V : Patch n Y → Coord n → Coord n} (hV : PoissonFieldLaw V) (x : Y) :
    0 ≤ poissonMetric ω V V x := by
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  rw [poissonMetric_in_patch hω hV hV c z hz]
  by_cases hv : V c z = 0
  · rw [hv, map_zero]
    exact le_rfl
  · exact (((hω.1 c).2.2 z hz).2.2.1 _ hv).le

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- Mean-zero Poincaré inequality with the global Dirichlet integral
    of the coordinate gradient and the unnormalized Kähler volume. -/
lemma poissonGradientPoincare {ω : Forms n Y} (hω : Kahler ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ f ∈ smoothPoissonScalars n Y,
      (∫ y, f y ∂(kahlerVolume ω)) = 0 →
      (∫ y, (f y)^2 ∂(kahlerVolume ω)) ≤
        K * (∫ y, poissonMetric ω (poissonGradientIn ω f)
          (poissonGradientIn ω f) y ∂(kahlerVolume ω)) := by
  obtain ⟨K,hK,hest⟩ := kahlerMeanZeroPoincare hω
  refine ⟨K,hK,?_⟩
  intro f hf hz
  have hV := poissonGradient_fieldLaw hω hf
  have hc := continuousOn_poissonGradientIn hω hf
  exact hest f hf _ (continuous_poissonMetric hω hV hV hc hc)
    (poissonMetric_in_patch hω hV hV) hz

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. Continuous real tangent fields form the core for the L²
   completion. Representatives are extended by zero off each patch to
   make equality on the coordinate domains imply literal equality. -/
def poissonFields (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] :
    Submodule ℝ (Patch n Y → Coord n → Coord n) where
  carrier := {V | PoissonFieldLaw V ∧
    (∀ c, ContinuousOn (V c) c.dom) ∧
    ∀ c z, z ∉ c.dom → V c z = 0}
  zero_mem' := by
    refine ⟨?_,fun _ => continuousOn_const,fun _ _ _ => rfl⟩
    intro c d z g _ _ _ _
    exact map_zero (fderiv ℝ g z)
  add_mem' := by
    intro V W hV hW
    refine ⟨?_,fun c => (hV.2.1 c).add (hW.2.1 c),?_⟩
    · intro c d z g hz hw hg he
      change fderiv ℝ g z (V c z + W c z) = V d (g z) + W d (g z)
      rw [map_add, hV.1 c d z g hz hw hg he, hW.1 c d z g hz hw hg he]
    · intro c z hz
      change V c z + W c z = 0
      rw [hV.2.2 c z hz, hW.2.2 c z hz, add_zero]
  smul_mem' := by
    intro a V hV
    refine ⟨?_,?_,?_⟩
    · intro c d z g hz hw hg he
      change fderiv ℝ g z (a • V c z) = a • V d (g z)
      rw [map_smul, hV.1 c d z g hz hw hg he]
    · intro c
      let T : Coord n →L[ℝ] Coord n := a • ContinuousLinearMap.id ℝ (Coord n)
      exact T.continuous.comp_continuousOn (hV.2.1 c)
    · intro c z hz
      change a • V c z = 0
      rw [hV.2.2 c z hz, smul_zero]

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/-- Extend a compatible continuous field by zero outside each domain. -/
def poissonFieldOf (V : Patch n Y → Coord n → Coord n)
    (hV : PoissonFieldLaw V) (hc : ∀ c, ContinuousOn (V c) c.dom) :
    ↥(poissonFields n Y) := by
  classical
  refine ⟨fun c => c.dom.indicator (V c),?_,?_,?_⟩
  · intro c d z g hz hw hg he
    change fderiv ℝ g z (c.dom.indicator (V c) z) =
      d.dom.indicator (V d) (g z)
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hw]
    exact hV c d z g hz hw hg he
  · intro c
    exact (hc c).congr (fun z hz => Set.indicator_of_mem hz _)
  · intro c z hz
    exact Set.indicator_of_notMem hz _

lemma poissonFieldOf_apply (V : Patch n Y → Coord n → Coord n)
    (hV : PoissonFieldLaw V) (hc : ∀ c, ContinuousOn (V c) c.dom)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    (poissonFieldOf V hV hc).val c z = V c z := by
  classical
  exact Set.indicator_of_mem hz _

private lemma poissonField_eq_of_pair {ω : Forms n Y} (hω : Kahler ω)
    {V W : ↥(poissonFields n Y)}
    (he : ∀ c z, z ∈ c.dom → ∀ w : Coord n,
      ω c z (V.val c z) (Complex.I • w) =
        ω c z (W.val c z) (Complex.I • w)) : V = W := by
  apply Subtype.ext
  funext c z
  by_cases hz : z ∈ c.dom
  · by_contra hne
    have hp := ((hω.1 c).2.2 z hz).2.2.1
      (V.val c z - W.val c z) (sub_ne_zero.mpr hne)
    rw [map_sub, ContinuousLinearMap.sub_apply, he c z hz, sub_self] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  · exact (V.property.2.2 c z hz).trans (W.property.2.2 c z hz).symm

private def poissonGradientField {ω : Forms n Y} (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) : ↥(poissonFields n Y) :=
  poissonFieldOf (poissonGradientIn ω f.val)
    (poissonGradient_fieldLaw hω f.property)
    (continuousOn_poissonGradientIn hω f.property)

private lemma poissonGradientField_pair {ω : Forms n Y} (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) (w : Coord n) :
    ω c z ((poissonGradientField hω f).val c z) (Complex.I • w) =
      fderiv ℝ (f.val ∘ c.param) z w := by
  unfold poissonGradientField
  rw [poissonFieldOf_apply _ _ _ c z hz]
  exact (kahlerGradientIn_spec (((hω.1 c).2.2 z hz).2.2.1)
    (fderiv ℝ (f.val ∘ c.param) z)).2 w

private lemma poissonScalarDeriv (f : ↥(smoothPoissonScalars n Y))
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    HasFDerivAt (f.val ∘ c.param) (fderiv ℝ (f.val ∘ c.param) z) z :=
  ((f.property.2 c z hz).differentiableAt (by simp)).hasFDerivAt

/-- The real gradient on smooth scalars, as a linear map into the
    continuous tangent fields. Linearity follows from metric duality. -/
def poissonGrad {ω : Forms n Y} (hω : Kahler ω) :
    ↥(smoothPoissonScalars n Y) →ₗ[ℝ] ↥(poissonFields n Y) where
  toFun := poissonGradientField hω
  map_add' := by
    intro f g
    apply poissonField_eq_of_pair hω
    intro c z hz w
    change ω c z ((poissonGradientField hω (f + g)).val c z) (Complex.I • w) =
      ω c z ((poissonGradientField hω f).val c z +
        (poissonGradientField hω g).val c z) (Complex.I • w)
    have hd : HasFDerivAt ((f + g).val ∘ c.param)
        (fderiv ℝ (f.val ∘ c.param) z + fderiv ℝ (g.val ∘ c.param) z) z :=
      (poissonScalarDeriv f c z hz).add (poissonScalarDeriv g c z hz)
    rw [poissonGradientField_pair hω (f + g) c z hz w,
      map_add (ω c z), ContinuousLinearMap.add_apply,
      poissonGradientField_pair hω f c z hz w,
      poissonGradientField_pair hω g c z hz w, hd.fderiv,
      ContinuousLinearMap.add_apply]
  map_smul' := by
    intro a f
    apply poissonField_eq_of_pair hω
    intro c z hz w
    change ω c z ((poissonGradientField hω (a • f)).val c z) (Complex.I • w) =
      ω c z (a • (poissonGradientField hω f).val c z) (Complex.I • w)
    let T : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
    have hd : HasFDerivAt ((a • f).val ∘ c.param)
        (T.comp (fderiv ℝ (f.val ∘ c.param) z)) z :=
      T.hasFDerivAt.comp z (poissonScalarDeriv f c z hz)
    rw [poissonGradientField_pair hω (a • f) c z hz w,
      map_smul (ω c z), ContinuousLinearMap.smul_apply,
      poissonGradientField_pair hω f c z hz w, hd.fderiv] <;> rfl

lemma poissonGrad_in_patch {ω : Forms n Y} (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) :
    (poissonGrad hω f).val c z = poissonGradientIn ω f.val c z :=
  poissonFieldOf_apply (poissonGradientIn ω f.val)
    (poissonGradient_fieldLaw hω f.property)
    (continuousOn_poissonGradientIn hω f.property) c z hz

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) 1 Y]
  [CompactSpace Y] [T2Space Y]

lemma poissonIntegrable {ω : Forms n Y} (hω : Kahler ω)
    {f : Y → ℝ} (hf : Continuous f) : Integrable f (kahlerVolume ω) := by
  letI : IsFiniteMeasure (kahlerVolume ω) := volume_finite hω
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-- Integration against the unnormalized Kähler volume on the smooth core. -/
def poissonMass {ω : Forms n Y} (hω : Kahler ω) :
    ↥(smoothPoissonScalars n Y) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂(kahlerVolume ω)
  map_add' := by
    intro f g
    exact integral_add (poissonIntegrable hω f.property.1)
      (poissonIntegrable hω g.property.1)
  map_smul' := by
    intro a f
    change (∫ x, a * f.val x ∂(kahlerVolume ω)) =
      a * (∫ x, f.val x ∂(kahlerVolume ω))
    exact integral_const_mul _ _

/-- Subtracting the volume average gives a mean-zero smooth test with
    exactly the same gradient. This permits testing the minimizer against
    every smooth real function, including constants. -/
lemma exists_poissonGrad_meanZero [Nonempty Y] {ω : Forms n Y} (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) :
    ∃ g : ↥(LinearMap.ker (poissonMass hω)),
      poissonGrad hω g.val = poissonGrad hω f := by
  let μ := kahlerVolume ω
  letI : IsFiniteMeasure μ := volume_finite hω
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  have hp : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos
      (volume_pos hω MeasurableSet.univ (x := x) Filter.univ_mem).ne'
      (measure_ne_top μ _)
  let a := poissonMass hω f / (μ Set.univ).toReal
  let k : ↥(smoothPoissonScalars n Y) :=
    ⟨fun _ => a,continuous_const,fun _ _ _ => contDiffAt_const⟩
  have hm : poissonMass hω k = poissonMass hω f := by
    change (∫ _x : Y, a ∂μ) = poissonMass hω f
    rw [integral_const, smul_eq_mul]
    change (μ Set.univ).toReal * (poissonMass hω f / (μ Set.univ).toReal) = _
    rw [mul_div_cancel₀ _ hp.ne']
  have hk : poissonGrad hω k = 0 := by
    apply poissonField_eq_of_pair hω
    intro c z hz w
    change ω c z ((poissonGradientField hω k).val c z) (Complex.I • w) =
      ω c z 0 (Complex.I • w)
    rw [poissonGradientField_pair hω k c z hz w, map_zero]
    change fderiv ℝ (fun _ : Coord n => a) z w = 0
    have hd : HasFDerivAt (fun _ : Coord n => a)
        (0 : Coord n →L[ℝ] ℝ) z := hasFDerivAt_const _ _
    exact congrArg (fun T : Coord n →L[ℝ] ℝ => T w) hd.fderiv
  have hzero : f - k ∈ LinearMap.ker (poissonMass hω) := by
    rw [LinearMap.mem_ker, map_sub, hm, sub_self]
  refine ⟨⟨f - k,hzero⟩,?_⟩
  change poissonGrad hω (f - k) = poissonGrad hω f
  rw [map_sub, hk, sub_zero]

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) 1 Y] [CompactSpace Y] [T2Space Y]

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. Full support of the Kähler volume makes the integrated
   metric definite on continuous fields and smooth scalar functions. -/
private lemma poissonContinuous_zero {ω : Forms n Y} (hω : Kahler ω)
    {f : Y → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hz : (∫ x, f x ∂(kahlerVolume ω)) = 0) : ∀ x, f x = 0 := by
  have hae : ∀ᵐ x ∂(kahlerVolume ω), f x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn)
      (poissonIntegrable hω hc)).mp hz
  intro x
  by_contra hx
  have hp : 0 < f x := lt_of_le_of_ne (hn x) (Ne.symm hx)
  let U := {y | 0 < f y}
  have ho : IsOpen U := isOpen_lt continuous_const hc
  have hm : kahlerVolume ω U = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    intro y hy
    exact (show 0 < f y from hy).ne'
  exact (volume_pos hω ho.measurableSet (ho.mem_nhds (show x ∈ U from hp))).ne' hm

/-- The real L² pairing of continuous tangent fields. -/
def poissonFieldPair (ω : Forms n Y) (V W : ↥(poissonFields n Y)) : ℝ :=
  ∫ x, poissonMetric ω V.val W.val x ∂(kahlerVolume ω)

private lemma poissonPairIntegrable {ω : Forms n Y} (hω : Kahler ω)
    (V W : ↥(poissonFields n Y)) :
    Integrable (poissonMetric ω V.val W.val) (kahlerVolume ω) :=
  poissonIntegrable hω (continuous_poissonMetric hω V.property.1 W.property.1
    V.property.2.1 W.property.2.1)

lemma poissonFieldPair_comm {ω : Forms n Y} (hω : Kahler ω)
    (V W : ↥(poissonFields n Y)) :
    poissonFieldPair ω V W = poissonFieldPair ω W V := by
  unfold poissonFieldPair
  apply integral_congr_ae
  apply ae_of_all
  intro x
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  rw [poissonMetric_in_patch hω V.property.1 W.property.1 c z hz,
    poissonMetric_in_patch hω W.property.1 V.property.1 c z hz]
  obtain ⟨halt,hJ,_,_⟩ := (hω.1 c).2.2 z hz
  have h := halt (V.val c z + Complex.I • W.val c z)
  simp only [map_add, ContinuousLinearMap.add_apply, halt, zero_add, add_zero] at h
  have h' := hJ (W.val c z) (Complex.I • V.val c z)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h'
  linarith only [h,h']

lemma poissonFieldPair_add_left {ω : Forms n Y} (hω : Kahler ω)
    (U V W : ↥(poissonFields n Y)) :
    poissonFieldPair ω (U + V) W =
      poissonFieldPair ω U W + poissonFieldPair ω V W := by
  unfold poissonFieldPair
  rw [← integral_add (poissonPairIntegrable hω U W) (poissonPairIntegrable hω V W)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  change poissonMetric ω (U + V).val W.val (c.param z) =
    poissonMetric ω U.val W.val (c.param z) + poissonMetric ω V.val W.val (c.param z)
  rw [poissonMetric_in_patch hω (U + V).property.1 W.property.1 c z hz,
    poissonMetric_in_patch hω U.property.1 W.property.1 c z hz,
    poissonMetric_in_patch hω V.property.1 W.property.1 c z hz]
  change ω c z (U.val c z + V.val c z) (Complex.I • W.val c z) = _
  rw [map_add, ContinuousLinearMap.add_apply]

lemma poissonFieldPair_smul_left {ω : Forms n Y} (hω : Kahler ω)
    (a : ℝ) (V W : ↥(poissonFields n Y)) :
    poissonFieldPair ω (a • V) W = a * poissonFieldPair ω V W := by
  unfold poissonFieldPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  change poissonMetric ω (a • V).val W.val (c.param z) =
    a * poissonMetric ω V.val W.val (c.param z)
  rw [poissonMetric_in_patch hω (a • V).property.1 W.property.1 c z hz,
    poissonMetric_in_patch hω V.property.1 W.property.1 c z hz]
  change ω c z (a • V.val c z) (Complex.I • W.val c z) = _
  rw [map_smul (ω c z) a (V.val c z), ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma poissonFieldPair_nonneg {ω : Forms n Y} (hω : Kahler ω)
    (V : ↥(poissonFields n Y)) : 0 ≤ poissonFieldPair ω V V :=
  integral_nonneg (poissonMetric_self_nonneg hω V.property.1)

lemma poissonFieldPair_definite {ω : Forms n Y} (hω : Kahler ω)
    (V : ↥(poissonFields n Y)) (hz : poissonFieldPair ω V V = 0) : V = 0 := by
  have he := poissonContinuous_zero hω
    (continuous_poissonMetric hω V.property.1 V.property.1
      V.property.2.1 V.property.2.1)
    (poissonMetric_self_nonneg hω V.property.1) hz
  apply Subtype.ext
  funext c z
  change V.val c z = 0
  by_cases h : z ∈ c.dom
  · have hv := he (c.param z)
    rw [poissonMetric_in_patch hω V.property.1 V.property.1 c z h] at hv
    by_contra hne
    exact (((hω.1 c).2.2 z h).2.2.1 _ hne).ne' hv
  · exact V.property.2.2 c z h

/-- The H¹ pairing on the smooth real scalar core. Its diagonal is the
    sum of the squared scalar and gradient L² norms. -/
def poissonSobolevPair {ω : Forms n Y} (hω : Kahler ω)
    (f g : ↥(smoothPoissonScalars n Y)) : ℝ :=
  (∫ x, f.val x * g.val x ∂(kahlerVolume ω)) +
    poissonFieldPair ω (poissonGrad hω f) (poissonGrad hω g)

lemma poissonSobolevPair_comm {ω : Forms n Y} (hω : Kahler ω)
    (f g : ↥(smoothPoissonScalars n Y)) :
    poissonSobolevPair hω f g = poissonSobolevPair hω g f := by
  unfold poissonSobolevPair
  rw [poissonFieldPair_comm hω (poissonGrad hω f) (poissonGrad hω g)]
  exact congrArg (fun t : ℝ => t + poissonFieldPair ω (poissonGrad hω g)
    (poissonGrad hω f)) (integral_congr_ae (ae_of_all _ fun x => mul_comm (f.val x) (g.val x)))

lemma poissonSobolevPair_add_left {ω : Forms n Y} (hω : Kahler ω)
    (f g k : ↥(smoothPoissonScalars n Y)) :
    poissonSobolevPair hω (f + g) k =
      poissonSobolevPair hω f k + poissonSobolevPair hω g k := by
  have he : (∫ x, (f + g).val x * k.val x ∂(kahlerVolume ω)) =
      (∫ x, f.val x * k.val x ∂(kahlerVolume ω)) +
      (∫ x, g.val x * k.val x ∂(kahlerVolume ω)) := by
    have hi : Integrable (fun x => f.val x * k.val x) (kahlerVolume ω) :=
      poissonIntegrable hω (f.property.1.mul k.property.1)
    have hj : Integrable (fun x => g.val x * k.val x) (kahlerVolume ω) :=
      poissonIntegrable hω (g.property.1.mul k.property.1)
    rw [← integral_add hi hj]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    exact add_mul (f.val x) (g.val x) (k.val x)
  unfold poissonSobolevPair
  rw [he, map_add, poissonFieldPair_add_left hω]
  ring

lemma poissonSobolevPair_smul_left {ω : Forms n Y} (hω : Kahler ω)
    (a : ℝ) (f g : ↥(smoothPoissonScalars n Y)) :
    poissonSobolevPair hω (a • f) g = a * poissonSobolevPair hω f g := by
  have he : (∫ x, (a • f).val x * g.val x ∂(kahlerVolume ω)) =
      a * (∫ x, f.val x * g.val x ∂(kahlerVolume ω)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_assoc a (f.val x) (g.val x))
  unfold poissonSobolevPair
  rw [he, map_smul, poissonFieldPair_smul_left hω, mul_add]

lemma poissonSobolevPair_nonneg {ω : Forms n Y} (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) : 0 ≤ poissonSobolevPair hω f f :=
  add_nonneg (integral_nonneg fun x => mul_self_nonneg (f.val x))
    (poissonFieldPair_nonneg hω _)

lemma poissonSobolevPair_definite {ω : Forms n Y} (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) (hz : poissonSobolevPair hω f f = 0) :
    f = 0 := by
  have hn : 0 ≤ ∫ x, f.val x * f.val x ∂(kahlerVolume ω) :=
    integral_nonneg fun x => mul_self_nonneg (f.val x)
  have hg := poissonFieldPair_nonneg hω (poissonGrad hω f)
  unfold poissonSobolevPair at hz
  have hi : (∫ x, f.val x * f.val x ∂(kahlerVolume ω)) = 0 := by
    linarith only [hn,hg,hz]
  have he := poissonContinuous_zero hω (f.property.1.mul f.property.1)
    (fun x => mul_self_nonneg (f.val x)) hi
  apply Subtype.ext
  funext x
  change f.val x = 0
  exact (mul_eq_zero.mp (he x)).elim id id

/-- On mean-zero smooth scalars the full squared H¹ norm is controlled
    by the squared L² norm of the gradient. This is the estimate needed
    to lift a Cauchy sequence of gradients to the scalar completion. -/
lemma poissonSobolevPoincare [ConnectedSpace Y] {ω : Forms n Y} (hω : Kahler ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ↥(smoothPoissonScalars n Y),
      poissonMass hω f = 0 →
      poissonSobolevPair hω f f ≤
        K * poissonFieldPair ω (poissonGrad hω f) (poissonGrad hω f) := by
  obtain ⟨K,hK,hest⟩ := poissonGradientPoincare hω
  refine ⟨K + 1,add_pos hK zero_lt_one,?_⟩
  intro f hz
  have he : poissonMetric ω (poissonGrad hω f).val (poissonGrad hω f).val =
      poissonMetric ω (poissonGradientIn ω f.val) (poissonGradientIn ω f.val) := by
    funext x
    obtain ⟨c,z,hz',rfl⟩ := patch_cover (n := n) x
    have hv := (poissonGrad hω f).property.1
    have hw := poissonGradient_fieldLaw hω f.property
    rw [poissonMetric_in_patch hω hv hv c z hz',
      poissonMetric_in_patch hω hw hw c z hz', poissonGrad_in_patch hω f c z hz']
  have h := hest f.val f.property hz
  simp only [pow_two] at h
  unfold poissonSobolevPair poissonFieldPair
  rw [he, add_mul, one_mul]
  exact add_le_add h le_rfl

end ComplexFiberBundle.Geometry.Mabuchi

end

noncomputable section

open MeasureTheory
open scoped Manifold Topology InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. Use the integrated pairings to construct the two pre-Hilbert
   spaces. The type synonym keeps their norms separate from any topology
   inherited from the ambient spaces of functions. -/
def PoissonPreHilbert {E : Type*} [AddCommGroup E] [Module ℝ E]
    (_P : InnerProductSpace.Core ℝ E) := E

section PreHilbert

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : InnerProductSpace.Core ℝ E)

instance poissonPreNormedGroup : NormedAddCommGroup (PoissonPreHilbert P) := by
  letI := P
  change NormedAddCommGroup E
  first
  | exact InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  | exact P.toNormedAddCommGroup

instance poissonPreInnerSpace : InnerProductSpace ℝ (PoissonPreHilbert P) := by
  letI := P
  let Q : PreInnerProductSpace.Core ℝ E := inferInstance
  exact InnerProductSpace.ofCore Q

/-- The underlying vector space is unchanged by the choice of pairing. -/
def poissonPreEquiv : E ≃ₗ[ℝ] PoissonPreHilbert P where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PreHilbert

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) 1 Y] [CompactSpace Y] [T2Space Y]
  {ω : Forms n Y}

/-- The real L² inner product on continuous tangent fields. -/
def poissonFieldCore (hω : Kahler ω) :
    InnerProductSpace.Core ℝ ↥(poissonFields n Y) where
  inner := poissonFieldPair ω
  conj_inner_symm := by
    intro V W
    exact poissonFieldPair_comm hω _ _
  re_inner_nonneg := poissonFieldPair_nonneg hω
  add_left := poissonFieldPair_add_left hω
  smul_left := by
    intros
    exact poissonFieldPair_smul_left hω _ _ _
  definite := poissonFieldPair_definite hω

/-- The real H¹ inner product on smooth scalar functions. -/
def poissonScalarCore (hω : Kahler ω) :
    InnerProductSpace.Core ℝ ↥(smoothPoissonScalars n Y) where
  inner := poissonSobolevPair hω
  conj_inner_symm := by
    intro f g
    exact poissonSobolevPair_comm hω _ _
  re_inner_nonneg := poissonSobolevPair_nonneg hω
  add_left := poissonSobolevPair_add_left hω
  smul_left := by
    intros
    exact poissonSobolevPair_smul_left hω _ _ _
  definite := poissonSobolevPair_definite hω

abbrev PoissonPreL2 (hω : Kahler ω) :=
  PoissonPreHilbert (poissonFieldCore hω)

abbrev PoissonPreH1 (hω : Kahler ω) :=
  PoissonPreHilbert (poissonScalarCore hω)

/-- L² tangent fields, completed in the integrated Kähler metric. -/
abbrev PoissonL2 (hω : Kahler ω) :=
  UniformSpace.Completion (PoissonPreL2 hω)

/-- H¹ is the completion of the smooth real scalar core in the sum of
    the scalar and gradient squared L² norms. -/
abbrev PoissonH1 (hω : Kahler ω) :=
  UniformSpace.Completion (PoissonPreH1 hω)

def poissonFieldIn (hω : Kahler ω) :
    ↥(poissonFields n Y) ≃ₗ[ℝ] PoissonPreL2 hω :=
  poissonPreEquiv (poissonFieldCore hω)

def poissonScalarIn (hω : Kahler ω) :
    ↥(smoothPoissonScalars n Y) ≃ₗ[ℝ] PoissonPreH1 hω :=
  poissonPreEquiv (poissonScalarCore hω)

lemma poissonFieldIn_inner (hω : Kahler ω) (V W : ↥(poissonFields n Y)) :
    ⟪poissonFieldIn hω V, poissonFieldIn hω W⟫_ℝ = poissonFieldPair ω V W :=
  rfl

lemma poissonScalarIn_inner (hω : Kahler ω)
    (f g : ↥(smoothPoissonScalars n Y)) :
    ⟪poissonScalarIn hω f, poissonScalarIn hω g⟫_ℝ =
      poissonSobolevPair hω f g := rfl

lemma poissonFieldIn_norm_sq (hω : Kahler ω) (V : ↥(poissonFields n Y)) :
    ‖poissonFieldIn hω V‖ ^ 2 = poissonFieldPair ω V V := by
  rw [← real_inner_self_eq_norm_sq, poissonFieldIn_inner]

lemma poissonScalarIn_norm_sq (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) :
    ‖poissonScalarIn hω f‖ ^ 2 = poissonSobolevPair hω f f := by
  rw [← real_inner_self_eq_norm_sq, poissonScalarIn_inner]

/-- The gradient has operator norm at most one for the full H¹ norm.
    This estimate needs no mean-zero condition. -/
def poissonPreGrad (hω : Kahler ω) : PoissonPreH1 hω →L[ℝ] PoissonPreL2 hω := by
  let D : PoissonPreH1 hω →ₗ[ℝ] PoissonPreL2 hω :=
    (poissonFieldIn hω).toLinearMap.comp
      ((poissonGrad hω).comp (poissonScalarIn hω).symm.toLinearMap)
  refine D.mkContinuous 1 ?_
  intro x
  obtain ⟨f,rfl⟩ := (poissonScalarIn hω).surjective x
  have hd : D (poissonScalarIn hω f) = poissonFieldIn hω (poissonGrad hω f) := by
    change poissonFieldIn hω (poissonGrad hω
      ((poissonScalarIn hω).symm (poissonScalarIn hω f))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [one_mul,hd]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [poissonFieldIn_norm_sq, poissonScalarIn_norm_sq]
  unfold poissonSobolevPair
  exact le_add_of_nonneg_left (integral_nonneg fun y => mul_self_nonneg (f.val y))

lemma poissonPreGrad_apply (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) :
    poissonPreGrad hω (poissonScalarIn hω f) =
      poissonFieldIn hω (poissonGrad hω f) := by
  change poissonFieldIn hω (poissonGrad hω
    ((poissonScalarIn hω).symm (poissonScalarIn hω f))) = _
  rw [LinearEquiv.symm_apply_apply]

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

/- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary scalar Poisson
   argument. The canonical maps into the completions preserve the two
   integrated pairings. The gradient extends by uniform continuity. -/
private def poissonCompletionIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : E →ₗ[ℝ] UniformSpace.Completion E where
  toFun x := (x : UniformSpace.Completion E)
  map_add' := by
    intro x y
    exact UniformSpace.Completion.coe_add x y
  map_smul' := by
    intro a x
    simp

private lemma poissonCompletionInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    ⟪poissonCompletionIn x, poissonCompletionIn y⟫_ℝ = ⟪x,y⟫_ℝ := by
  change ⟪(x : UniformSpace.Completion E), (y : UniformSpace.Completion E)⟫_ℝ = _
  simp

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) 1 Y] [CompactSpace Y] [T2Space Y]
  {ω : Forms n Y}

/-- The inclusion of continuous real tangent fields in their L² completion. -/
def poissonL2In (hω : Kahler ω) :
    ↥(poissonFields n Y) →ₗ[ℝ] PoissonL2 hω :=
  poissonCompletionIn.comp (poissonFieldIn hω).toLinearMap

/-- The inclusion of smooth real functions in their H¹ completion. -/
def poissonH1In (hω : Kahler ω) :
    ↥(smoothPoissonScalars n Y) →ₗ[ℝ] PoissonH1 hω :=
  poissonCompletionIn.comp (poissonScalarIn hω).toLinearMap

lemma poissonL2In_inner (hω : Kahler ω) (V W : ↥(poissonFields n Y)) :
    ⟪poissonL2In hω V, poissonL2In hω W⟫_ℝ = poissonFieldPair ω V W := by
  exact (poissonCompletionInner (poissonFieldIn hω V)
    (poissonFieldIn hω W)).trans (poissonFieldIn_inner hω V W)

lemma poissonH1In_inner (hω : Kahler ω)
    (f g : ↥(smoothPoissonScalars n Y)) :
    ⟪poissonH1In hω f, poissonH1In hω g⟫_ℝ = poissonSobolevPair hω f g := by
  exact (poissonCompletionInner (poissonScalarIn hω f)
    (poissonScalarIn hω g)).trans (poissonScalarIn_inner hω f g)

/-- The gradient on H¹, defined by extending the bounded gradient on
    the smooth core into the completion of continuous tangent fields. -/
def poissonWeakGrad (hω : Kahler ω) : PoissonH1 hω → PoissonL2 hω :=
  UniformSpace.Completion.map (poissonPreGrad hω)

lemma continuous_poissonWeakGrad (hω : Kahler ω) :
    Continuous (poissonWeakGrad hω) := by
  unfold poissonWeakGrad
  exact UniformSpace.Completion.continuous_map

lemma poissonWeakGrad_in (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) :
    poissonWeakGrad hω (poissonH1In hω f) =
      poissonL2In hω (poissonGrad hω f) := by
  change UniformSpace.Completion.map (poissonPreGrad hω)
    (↑(poissonScalarIn hω f) : PoissonH1 hω) =
    (↑(poissonFieldIn hω (poissonGrad hω f)) : PoissonL2 hω)
  rw [UniformSpace.Completion.map_coe (poissonPreGrad hω).uniformContinuous,
    poissonPreGrad_apply]

private def poissonOne : ↥(smoothPoissonScalars n Y) :=
  ⟨fun _ => 1, continuous_const, fun _ _ _ => contDiffAt_const⟩

private lemma poissonGrad_one (hω : Kahler ω) :
    poissonGrad hω poissonOne = 0 := by
  apply poissonField_eq_of_pair hω
  intro c z hz w
  change ω c z ((poissonGradientField hω poissonOne).val c z)
    (Complex.I • w) = ω c z 0 (Complex.I • w)
  rw [poissonGradientField_pair hω poissonOne c z hz w, map_zero]
  change fderiv ℝ (fun _ : Coord n => (1 : ℝ)) z w = 0
  have hd : HasFDerivAt (fun _ : Coord n => (1 : ℝ))
      (0 : Coord n →L[ℝ] ℝ) z := hasFDerivAt_const _ _
  exact congrArg (fun T : Coord n →L[ℝ] ℝ => T w) hd.fderiv

/-- Integration on H¹ is the continuous extension of integration on
    smooth scalars. The H¹ pairing with one has zero gradient term. -/
def poissonH1Integral (hω : Kahler ω) (u : PoissonH1 hω) : ℝ :=
  ⟪u, poissonH1In hω poissonOne⟫_ℝ

lemma continuous_poissonH1Integral (hω : Kahler ω) :
    Continuous (poissonH1Integral hω) := by
  unfold poissonH1Integral
  exact continuous_id.inner continuous_const

lemma poissonH1Integral_in (hω : Kahler ω)
    (f : ↥(smoothPoissonScalars n Y)) :
    poissonH1Integral hω (poissonH1In hω f) = poissonMass hω f := by
  rw [poissonH1Integral, poissonH1In_inner, poissonSobolevPair,
    poissonGrad_one hω]
  have hz : poissonFieldPair ω (poissonGrad hω f) 0 = 0 := by
    rw [← poissonL2In_inner hω, map_zero, inner_zero_right]
  rw [hz, add_zero]
  change (∫ x, f.val x * 1 ∂(kahlerVolume ω)) =
    ∫ x, f.val x ∂(kahlerVolume ω)
  simp only [mul_one]

/-- Gradients of smooth tests considered as elements of L². -/
def poissonTestGrad (hω : Kahler ω) :
    ↥(smoothPoissonScalars n Y) →ₗ[ℝ] PoissonL2 hω :=
  (poissonL2In hω).comp (poissonGrad hω)

/- Poincaré's inequality lifts every limit of smooth gradients to H¹.
   Subtract the mean before taking the limit, so the estimate applies
   to every pairwise difference of the approximating functions. -/
lemma poissonLiftGradient [ConnectedSpace Y] (hω : Kahler ω)
    (v : PoissonL2 hω)
    (hv : v ∈ closure ((LinearMap.range (poissonTestGrad hω)) :
      Set (PoissonL2 hω))) :
    ∃ u : PoissonH1 hω, poissonH1Integral hω u = 0 ∧
      poissonWeakGrad hω u = v := by
  classical
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have hall (i : ℕ) : ∃ f : ↥(smoothPoissonScalars n Y),
      poissonMass hω f = 0 ∧ poissonTestGrad hω f = s i := by
    obtain ⟨f,hf⟩ := hs i
    obtain ⟨g,hg⟩ := exists_poissonGrad_meanZero hω f
    refine ⟨g.val,LinearMap.mem_ker.mp g.property,?_⟩
    change poissonL2In hω (poissonGrad hω g.val) = s i
    rw [hg]
    exact hf
  let f (i : ℕ) := (hall i).choose
  have hz (i : ℕ) : poissonMass hω (f i) = 0 :=
    (hall i).choose_spec.1
  have hf (i : ℕ) : poissonTestGrad hω (f i) = s i :=
    (hall i).choose_spec.2
  obtain ⟨K,hK,hP⟩ := poissonSobolevPoincare hω
  have hbound (g : ↥(smoothPoissonScalars n Y))
      (hg : poissonMass hω g = 0) :
      ‖poissonH1In hω g‖ ^ 2 ≤ K * ‖poissonTestGrad hω g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪poissonH1In hω g, poissonH1In hω g⟫_ℝ ≤
      K * ⟪poissonL2In hω (poissonGrad hω g),
        poissonL2In hω (poissonGrad hω g)⟫_ℝ
    rw [poissonH1In_inner, poissonL2In_inner]
    exact hP g hg
  let a : ℕ → PoissonH1 hω := fun i => poissonH1In hω (f i)
  have hdist (i j : ℕ) : dist (a i) (a j) ^ 2 ≤
      K * dist (s i) (s j) ^ 2 := by
    have hzero : poissonMass hω (f i - f j) = 0 := by
      rw [map_sub, hz i, hz j, sub_zero]
    have h := hbound (f i - f j) hzero
    rw [map_sub (poissonH1In hω), map_sub (poissonTestGrad hω),
      hf i, hf j, ← dist_eq_norm, ← dist_eq_norm] at h
    exact h
  have hc : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hk : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq
      (ε / Real.sqrt K) (div_pos hε hk)
    refine ⟨N,?_⟩
    intro i hi j hj
    have hlt := (lt_div_iff₀ hk).mp (hN i hi j hj)
    have hn : 0 ≤ dist (s i) (s j) * Real.sqrt K :=
      mul_nonneg dist_nonneg hk.le
    have hsq : (dist (s i) (s j) * Real.sqrt K)^2 < ε^2 := by
      rw [pow_two, pow_two]
      exact mul_self_lt_mul_self hn hlt
    rw [mul_pow, Real.sq_sqrt hK.le, mul_comm _ K] at hsq
    exact lt_of_not_ge (fun h =>
      (not_le.mpr ((hdist i j).trans_lt hsq)) (pow_le_pow_left₀ hε.le h 2))
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u,?_,?_⟩
  · have hm : Tendsto (fun i => poissonH1Integral hω (a i)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun _i : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds
      apply h0.congr'
      exact Eventually.of_forall (fun i =>
        ((poissonH1Integral_in hω (f i)).trans (hz i)).symm)
    exact tendsto_nhds_unique
      (((continuous_poissonH1Integral hω).tendsto u).comp hu) hm
  · have hg : Tendsto (fun i => poissonWeakGrad hω (a i)) atTop (𝓝 v) := by
      apply ht.congr'
      exact Eventually.of_forall (fun i =>
        ((poissonWeakGrad_in hω (f i)).trans (hf i)).symm)
    exact tendsto_nhds_unique
      (((continuous_poissonWeakGrad hω).tendsto u).comp hu) hg

/- Orthogonal projection onto the closed space of gradients realizes
   the minimum of the squared distance to twice the given field.
   Orthogonality is the Euler equation of this quadratic minimization. -/
private lemma poissonProjection {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G]
    (S : Submodule ℝ G) (b : G) :
    ∃ v ∈ closure (S : Set G), ∀ w ∈ S, ⟪v,w⟫_ℝ = ⟪b,w⟫_ℝ := by
  let K := S.topologicalClosure
  have hclosed : IsClosed (K : Set G) := isClosed_closure
  letI : CompleteSpace K := hclosed.completeSpace_coe
  have hex : ∃ v ∈ K, b - v ∈ Kᗮ := by
    first
    | exact ⟨K.starProjection b, K.starProjection_mem b,
        K.sub_starProjection_mem_orthogonal b⟩
    | exact ⟨_, (K.orthogonalProjectionOnto b).property,
        K.sub_starProjection_mem_orthogonal b⟩
    | exact ⟨_, (K.orthogonalProjection b).property,
        K.sub_orthogonalProjection_mem_orthogonal b⟩
  obtain ⟨v,hv,ho⟩ := hex
  refine ⟨v,hv,?_⟩
  intro w hw
  have hwK : w ∈ K := subset_closure hw
  have he : ⟪b - v,w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact ho w hwK
  rw [inner_sub_left] at he
  exact (sub_eq_zero.mp he).symm

/-- Harmonic maps to (ℋ₀,g_{L²}), line 2219, auxiliary weak scalar
    divergence equation for the componentwise potential argument.
    Holomorphic patches represent the real tangent bundle, with
    g(X,Z) = ω(X,JZ) and the unnormalized volume ωⁿ/n!. The left
    inner product is the integrated metric on the L² completion.
    No holomorphicity of V or nonzero-energy condition is required. -/
theorem weakPoissonForDivergence [ConnectedSpace Y] (_hn : 1 ≤ n)
    (hω : Kahler ω) (V : Patch n Y → Coord n → Coord n)
    (hV : PoissonFieldLaw V)
    (hs : ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) (V c) z) :
    ∃ u : PoissonH1 hω, poissonH1Integral hω u = 0 ∧
      ∀ φ : ↥(smoothPoissonScalars n Y),
        ⟪poissonWeakGrad hω u, poissonL2In hω (poissonGrad hω φ)⟫_ℝ =
          2 * (∫ x, poissonMetric ω V (poissonGradientIn ω φ.val) x
            ∂(kahlerVolume ω)) := by
  have hc (c : Patch n Y) : ContinuousOn (V c) c.dom :=
    fun z hz => (hs c z hz).continuousAt.continuousWithinAt
  let W := poissonFieldOf V hV hc
  obtain ⟨v,hv,hort⟩ := poissonProjection
    (LinearMap.range (poissonTestGrad hω)) ((2 : ℝ) • poissonL2In hω W)
  obtain ⟨u,hzero,hgrad⟩ := poissonLiftGradient hω v hv
  refine ⟨u,hzero,?_⟩
  intro φ
  have htest : poissonTestGrad hω φ ∈ LinearMap.range (poissonTestGrad hω) :=
    ⟨φ,rfl⟩
  have he := hort (poissonTestGrad hω φ) htest
  rw [inner_smul_left] at he
  change ⟪v, poissonL2In hω (poissonGrad hω φ)⟫_ℝ =
    2 * ⟪poissonL2In hω W, poissonL2In hω (poissonGrad hω φ)⟫_ℝ at he
  rw [hgrad, he, poissonL2In_inner]
  apply congrArg (fun t : ℝ => 2 * t)
  unfold poissonFieldPair
  apply integral_congr_ae
  apply ae_of_all
  intro x
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  rw [poissonMetric_in_patch hω W.property.1 (poissonGrad hω φ).property.1 c z hz,
    poissonMetric_in_patch hω hV (poissonGradient_fieldLaw hω φ.property) c z hz,
    poissonGrad_in_patch hω φ c z hz]
  have hw : W.val c z = V c z := poissonFieldOf_apply V hV hc c z hz
  rw [hw]

end ComplexFiberBundle.Geometry.Mabuchi

end