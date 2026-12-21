import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

/- Associated relatively Kähler bundles, Example 4.28, line 1807.
   We use the real density description of the symplectic volume ω^n/n!.
   In real coordinates its coefficient is the square root of the absolute
   determinant of the alternating form. The coordinate Haar measure gives
   the real and imaginary coordinate frame covolume one. -/

private def coordinates (n : ℕ) : RealCoord n ≃ₗ[ℝ] Coord n where
  toFun := complexify
  invFun z j := if j.2 then (z j.1).im else (z j.1).re
  left_inv p := by
    funext j
    rcases j with ⟨i,b⟩
    cases b <;> simp [complexify]
  right_inv z := by
    funext i
    exact Complex.re_add_im (z i)
  map_add' p q := by
    funext i
    apply Complex.ext <;> simp [complexify]
  map_smul' a p := by
    funext i
    apply Complex.ext <;> simp [complexify]

def realFrame (n : ℕ) : Module.Basis (Fin n × Bool) ℝ (Coord n) :=
  (Pi.basisFun ℝ (Fin n × Bool)).map (coordinates n)

abbrev chartLebesgue (n : ℕ) : Measure (Coord n) := (realFrame n).addHaar

variable {n : ℕ}

def formMatrix (A : Bilinear n) : Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  Matrix.of fun i j => A (realFrame n j) (realFrame n i)

def symplecticDensity (A : Bilinear n) : ℝ := Real.sqrt |(formMatrix A).det|

private lemma expandCovector {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Coord n)) (L : Coord n →L[ℝ] ℝ) (x : Coord n) :
    L x = ∑ i, b.repr x i * L (b i) := by
  calc
    L x = L (∑ i, b.repr x i • b i) := congrArg L (b.sum_repr x).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

private lemma density_pos (A : Bilinear n)
    (h : ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v)) :
    0 < symplecticDensity A := by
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
    have hp := h (v - w) (sub_ne_zero.mpr hne)
    rw [expandCovector b (A (v - w)) (Complex.I • (v - w))] at hp
    simp only [ha, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at hp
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
  unfold symplecticDensity
  apply Real.sqrt_pos.mpr
  apply abs_pos.mpr
  rw [hm, LinearMap.det_toMatrix]
  intro hz
  have hd : LinearMap.det e.symm.toLinearMap * LinearMap.det D = 1 := by
    rw [← LinearMap.det_comp, hinv, LinearMap.det_id]
  rw [hz, mul_zero] at hd
  exact zero_ne_one hd

private lemma density_change {A B : Bilinear n} (T : Coord n →L[ℝ] Coord n)
    (h : ∀ v w, A v w = B (T v) (T w)) :
    symplecticDensity A = |T.det| * symplecticDensity B := by
  let b := realFrame n
  let L := LinearMap.toMatrix b b T.toLinearMap
  have hL (i j : Fin n × Bool) : L i j = b.repr (T (b j)) i := by
    change LinearMap.toMatrix b b T.toLinearMap i j = _
    rw [LinearMap.toMatrix_apply] <;> rfl
  have hm : formMatrix A = L.transpose * (formMatrix B * L) := by
    ext i j
    change A (b j) (b i) = (L.transpose * (formMatrix B * L)) i j
    rw [h, expandCovector b (B (T (b j))) (T (b i)), Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Matrix.transpose_apply, hL]
    apply congrArg (fun r : ℝ => b.repr (T (b i)) k * r)
    change B.flip (b k) (T (b j)) = (formMatrix B * L) k j
    rw [expandCovector b (B.flip (b k)) (T (b j)), Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [hL]
    exact mul_comm _ _
  have hd : L.det = T.det := by
    change (LinearMap.toMatrix b b T.toLinearMap).det = _
    rw [LinearMap.det_toMatrix] <;> rfl
  unfold symplecticDensity
  rw [hm, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, hd]
  rw [mul_comm (formMatrix B).det T.det, ← mul_assoc, ← pow_two, abs_mul,
    abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma density_continuous (m : ℕ) :
    Continuous (symplecticDensity (n := m)) := by
  have he (i j : Fin m × Bool) :
      Continuous (fun A : Bilinear m => formMatrix A i j) := by
    have h₀ : Continuous (fun A : Bilinear m => A) := continuous_id
    have h₁ : Continuous (fun A : Bilinear m => A (realFrame m j)) :=
      h₀.clm_apply continuous_const
    exact h₁.clm_apply continuous_const
  unfold symplecticDensity
  apply Continuous.sqrt
  apply Continuous.abs
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply continuous_finsetSum
  intro σ _
  apply Continuous.mul continuous_const
  apply continuous_finsetProd
  intro i _
  exact he _ _

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

private lemma param_measurable (c : Patch n Y) : Measurable c.param := by
  have hm : Measurable (coordinates n).symm :=
    (coordinates n).symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have he : (c.param ∘ complexify) ∘ (coordinates n).symm = c.param := by
    funext z
    exact congrArg c.param ((coordinates n).apply_symm_apply z)
  rw [← he]
  exact c.meas.comp hm

private lemma param_injective (c : Patch n Y) : Set.InjOn c.param c.dom := by
  obtain ⟨r,hr⟩ := c.inverse
  intro z hz w hw he
  exact (hr z hz).1.symm.trans ((congrArg r he).trans (hr w hw).1)

lemma param_nhds (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    {S : Set (Coord n)} (hS : S ∈ 𝓝 z) : c.param '' S ∈ 𝓝 (c.param z) := by
  obtain ⟨r,hr⟩ := c.inverse
  have ht : S ∈ 𝓝 (r (c.param z)) := by
    rw [(hr z hz).1]
    exact hS
  have hn : r ⁻¹' S ∈ 𝓝 (c.param z) := (hr z hz).2.continuousAt ht
  refine mem_of_superset (inter_mem (c.openImage.mem_nhds ⟨z,hz,rfl⟩) hn) ?_
  rintro _ ⟨⟨w,hw,rfl⟩,hwr⟩
  change r (c.param w) ∈ S at hwr
  rw [(hr w hw).1] at hwr
  exact ⟨w,hwr,rfl⟩

/-- The ordinary holomorphic charts give patches, using a measurable
    extension of each inverse chart outside its coordinate domain. -/
lemma patch_cover [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) 1 Y] (x : Y) :
    ∃ (c : Patch n Y) (z : Coord n), z ∈ c.dom ∧ c.param z = x := by
  classical
  let e := chartAt (Coord n) x
  let p : Coord n → Y := fun z => if z ∈ e.target then e.symm z else x
  have hp {z : Coord n} (hz : z ∈ e.target) : p z = e.symm z := if_pos hz
  have hm : Measurable p := by
    apply measurable_of_isOpen
    intro S hS
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' S) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      intro z hz
      exact inter_mem (e.open_target.mem_nhds hz.1)
        (e.symm.continuousAt hz.1 (hS.mem_nhds hz.2))
    by_cases hx : x ∈ S
    · have he : p ⁻¹' S = (e.target ∩ e.symm ⁻¹' S) ∪ e.targetᶜ := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,hx]
      rw [he]
      exact ho.measurableSet.union e.open_target.measurableSet.compl
    · have he : p ⁻¹' S = e.target ∩ e.symm ⁻¹' S := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,hx]
      rw [he]
      exact ho.measurableSet
  have him : p '' e.target = e.source := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hp hz]
      exact e.map_target hz
    · intro hy
      exact ⟨e y,e.map_source hy,(hp (e.map_source hy)).trans (e.left_inv hy)⟩
  have hhol (z : Coord n) (hz : z ∈ e.target) :
      MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) p z := by
    have h : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e.symm z := by
      exact (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) x).mdifferentiableAt_symm hz
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact hp hw
  have hc : Measurable (complexify (n := n)) :=
    (coordinates n).toLinearMap.continuous_of_finiteDimensional.measurable
  let c : Patch n Y :=
    { dom := e.target
      param := p
      openDom := e.open_target
      openImage := by rw [him]; exact e.open_source
      meas := hm.comp hc
      hol := hhol
      inverse := by
        refine ⟨e, ?_⟩
        intro z hz
        rw [hp hz]
        refine ⟨e.right_inv hz, ?_⟩
        exact (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) x).mdifferentiableAt
          (e.map_target hz) }
  have hx : x ∈ e.source := mem_chart_source _ _
  exact ⟨c,e x,e.map_source hx,(hp (e.map_source hx)).trans (e.left_inv hx)⟩

private def patchVolume (ω : Forms n Y) (c : Patch n Y) : Measure Y :=
  Measure.map c.param (((chartLebesgue n).restrict c.dom).withDensity
    (fun z => ENNReal.ofReal (symplecticDensity (ω c z))))

/-- The Kähler volume, glued from the real symplectic densities on the
    holomorphic parametrizations. -/
def kahlerVolume (ω : Forms n Y) : Measure Y := sSup (Set.range (patchVolume ω))

private lemma patch_le (ω : Forms n Y) (c : Patch n Y) :
    patchVolume ω c ≤ kahlerVolume ω := by
  unfold kahlerVolume
  exact le_sSup ⟨c,rfl⟩

private lemma patch_apply (ω : Forms n Y) (c : Patch n Y)
    {S : Set Y} (hS : MeasurableSet S) :
    patchVolume ω c S = ∫⁻ z in c.dom ∩ c.param ⁻¹' S,
      ENNReal.ofReal (symplecticDensity (ω c z)) ∂(chartLebesgue n) := by
  simp only [patchVolume, Measure.map_apply (param_measurable c) hS,
    withDensity_apply _ ((param_measurable c) hS),
    Measure.restrict_restrict ((param_measurable c) hS), Set.inter_comm]

/-- On an overlap the Jacobian of the coordinate change cancels the
    change in the symplectic density. -/
private lemma overlap_le {ω : Forms n Y} (hω : Kahler ω) (c d : Patch n Y)
    {S : Set Y} (hS : MeasurableSet S) (hSc : S ⊆ c.param '' c.dom) :
    patchVolume ω d S ≤ patchVolume ω c S := by
  obtain ⟨r,hr⟩ := c.inverse
  let g := r ∘ d.param
  let D := d.dom ∩ d.param ⁻¹' S
  have inv (y : Y) (hy : y ∈ c.param '' c.dom) :
      r y ∈ c.dom ∧ c.param (r y) = y ∧
      MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r y := by
    obtain ⟨w,hw,rfl⟩ := hy
    refine ⟨?_,congrArg c.param (hr w hw).1,(hr w hw).2⟩
    rw [(hr w hw).1]
    exact hw
  have back (z : Coord n) (hz : z ∈ D) :
      g z ∈ c.dom ∧ c.param (g z) = d.param z ∧
      MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r (d.param z) :=
    inv (d.param z) (hSc hz.2)
  have hg (z : Coord n) (hz : z ∈ D) : DifferentiableAt ℂ g z := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact (back z hz).2.2.comp z (d.hol z hz.1)
  have law (z : Coord n) (hz : z ∈ D) :
      symplecticDensity (ω d z) =
        |(fderiv ℝ g z).det| * symplecticDensity (ω c (g z)) := by
    refine density_change (fderiv ℝ g z)
      (hω.2 d c z g hz.1 (back z hz).1 (hg z hz) ?_)
    have hn : d.param ⁻¹' (c.param '' c.dom) ∈ 𝓝 z :=
      (d.hol z hz.1).continuousAt (c.openImage.mem_nhds (hSc hz.2))
    filter_upwards [hn] with w hw
    exact (inv (d.param w) hw).2.1.symm
  have hD : MeasurableSet D :=
    d.openDom.measurableSet.inter ((param_measurable d) hS)
  have hinj : Set.InjOn g D := by
    intro z hz w hw he
    apply param_injective d hz.1 hw.1
    exact (back z hz).2.1.symm.trans
      ((congrArg c.param he).trans (back w hw).2.1)
  have hsub : g '' D ⊆ c.dom ∩ c.param ⁻¹' S := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨(back z hz).1,?_⟩
    change c.param (g z) ∈ S
    rw [(back z hz).2.1]
    exact hz.2
  have hf : ∀ z ∈ D, HasFDerivWithinAt g (fderiv ℝ g z) D z :=
    fun z hz => ((hg z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  let F := fun w => ENNReal.ofReal (symplecticDensity (ω c w))
  rw [patch_apply ω d hS, patch_apply ω c hS]
  calc
    _ = ∫⁻ w in g '' D, F w ∂(chartLebesgue n) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (chartLebesgue n) hD hf hinj F]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hD] with z hz
      rw [law z hz, ENNReal.ofReal_mul (abs_nonneg _)] <;> rfl
    _ ≤ _ := lintegral_mono_set hsub

lemma volume_in_chart {ω : Forms n Y} (hω : Kahler ω) (c : Patch n Y)
    {S : Set Y} (hS : MeasurableSet S) (hSc : S ⊆ c.param '' c.dom) :
    kahlerVolume ω S = ∫⁻ z in c.dom ∩ c.param ⁻¹' S,
      ENNReal.ofReal (symplecticDensity (ω c z)) ∂(chartLebesgue n) := by
  rw [← patch_apply ω c hS]
  refine le_antisymm ?_ (patch_le ω c S)
  have hub : kahlerVolume ω ≤ patchVolume ω c + (kahlerVolume ω).restrict Sᶜ := by
    unfold kahlerVolume
    refine sSup_le ?_
    rintro _ ⟨d,rfl⟩
    refine Measure.le_iff.mpr ?_
    intro T hT
    rw [Measure.add_apply, Measure.restrict_apply hT]
    have ht : T ⊆ (T ∩ S) ∪ (T ∩ Sᶜ) := by
      intro y hy
      by_cases h : y ∈ S
      · exact Or.inl ⟨hy,h⟩
      · exact Or.inr ⟨hy,h⟩
    calc
      _ ≤ patchVolume ω d ((T ∩ S) ∪ (T ∩ Sᶜ)) := measure_mono ht
      _ ≤ patchVolume ω d (T ∩ S) + patchVolume ω d (T ∩ Sᶜ) :=
        measure_union_le _ _
      _ ≤ _ := add_le_add
        ((overlap_le hω c d (hT.inter hS)
          (Set.inter_subset_right.trans hSc)).trans (measure_mono Set.inter_subset_left))
        (patch_le ω d _)
  have h := hub S
  rw [Measure.add_apply, Measure.restrict_apply hS, Set.inter_compl_self,
    measure_empty, add_zero] at h
  exact h

section LocalMass

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) 1 Y]

private lemma volume_locally_finite {ω : Forms n Y} (hω : Kahler ω) :
    IsLocallyFiniteMeasure (kahlerVolume ω) := by
  constructor
  intro x
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.openDom.mem_nhds hz)
  let B := Metric.closedBall z r
  let U := interior (c.param '' B)
  have hB : IsCompact B := isCompact_closedBall z r
  have hU : IsOpen U := isOpen_interior
  have hu : U ⊆ c.param '' B := interior_subset
  have hx : c.param z ∈ U := mem_interior_iff_mem_nhds.mpr
    (param_nhds c hz (Metric.closedBall_mem_nhds z hr))
  have hinside : c.dom ∩ c.param ⁻¹' U ⊆ B := by
    intro w hw
    obtain ⟨v,hv,he⟩ := hu hw.2
    exact (param_injective c (hs hv) hw.1 he) ▸ hv
  have hc : ContinuousOn (fun w => symplecticDensity (ω c w)) c.dom :=
    (density_continuous n).comp_continuousOn (hω.1 c).1.continuousOn
  obtain ⟨M,hM⟩ := hB.bddAbove_image (hc.mono hs)
  refine ⟨U,hU.mem_nhds hx,?_⟩
  rw [volume_in_chart hω c hU.measurableSet (hu.trans (Set.image_mono hs))]
  calc
    _ ≤ ∫⁻ w in B, ENNReal.ofReal (symplecticDensity (ω c w)) ∂(chartLebesgue n) :=
      lintegral_mono_set hinside
    _ ≤ ∫⁻ _w in B, ENNReal.ofReal M ∂(chartLebesgue n) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB.measurableSet] with w hw
      exact ENNReal.ofReal_le_ofReal (hM ⟨w,hw,rfl⟩)
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.measure_lt_top

lemma volume_finite [CompactSpace Y] [T2Space Y] {ω : Forms n Y} (hω : Kahler ω) :
    IsFiniteMeasure (kahlerVolume ω) := by
  letI : IsLocallyFiniteMeasure (kahlerVolume ω) := volume_locally_finite hω
  exact ⟨isCompact_univ.measure_lt_top⟩

lemma volume_pos {ω : Forms n Y} (hω : Kahler ω) {S : Set Y}
    (hS : MeasurableSet S) {x : Y} (hx : S ∈ 𝓝 x) : 0 < kahlerVolume ω S := by
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
  have hp := density_pos (ω c z) (((hω.1 c).2.2 z hz).2.2.1)
  have hc : ContinuousOn (fun w => symplecticDensity (ω c w)) c.dom :=
    (density_continuous n).comp_continuousOn (hω.1 c).1.continuousOn
  have hn : {w | symplecticDensity (ω c z) / 2 < symplecticDensity (ω c w)} ∈ 𝓝 z :=
    (hc.continuousAt (c.openDom.mem_nhds hz)) (Ioi_mem_nhds (half_lt_self hp))
  have ht : c.param ⁻¹' S ∈ 𝓝 z := (c.hol z hz).continuousAt hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (c.openDom.mem_nhds hz) ht) hn)
  refine lt_of_lt_of_le ?_ (patch_le ω c S)
  rw [patch_apply ω c hS]
  calc
    0 < ∫⁻ _w in Metric.ball z r, ENNReal.ofReal (symplecticDensity (ω c z) / 2)
          ∂(chartLebesgue n) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      have hb : 0 < chartLebesgue n (Metric.ball z r) :=
        Metric.isOpen_ball.measure_pos _ ⟨z,Metric.mem_ball_self hr⟩
      exact pos_iff_ne_zero.mpr
        (mul_ne_zero (ENNReal.ofReal_pos.mpr (half_pos hp)).ne' hb.ne')
    _ ≤ ∫⁻ w in Metric.ball z r, ENNReal.ofReal (symplecticDensity (ω c w))
          ∂(chartLebesgue n) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hs hw).2)
    _ ≤ _ := lintegral_mono_set (fun _ hw => (hs hw).1)

end LocalMass

variable [BorelSpace Y]

private lemma push_mono (e : Y ≃ₜ Y) {μ ν : Measure Y} (h : μ ≤ ν) :
    Measure.map e μ ≤ Measure.map e ν := by
  refine Measure.le_iff.mpr ?_
  intro S hS
  rw [Measure.map_apply e.continuous.measurable hS,
    Measure.map_apply e.continuous.measurable hS]
  exact h _

private lemma cancel_push (e : Y ≃ₜ Y) (μ : Measure Y) :
    Measure.map e.symm (Measure.map e μ) = μ := by
  have he : e.symm ∘ e = id := by
    funext x
    exact e.symm_apply_apply x
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    he, Measure.map_id]

private lemma move_volume (k : Bihol n Y) {ω : Forms n Y} (hk : pull k ω = ω)
    (c : Patch n Y) : Measure.map k.e (patchVolume ω c) = patchVolume ω (move k c) := by
  have he : ω (move k c) = ω c := congrFun hk c
  unfold patchVolume
  rw [Measure.map_map k.e.continuous.measurable (param_measurable c), he] <;> rfl

/-- A stabilizing biholomorphism preserves the Kähler volume, including
    when it permutes the connected components. -/
theorem mapKahlerVolume (k : Bihol n Y) {ω : Forms n Y} (hk : pull k ω = ω) :
    Measure.map k.e (kahlerVolume ω) = kahlerVolume ω := by
  have hle : kahlerVolume ω ≤ Measure.map k.e.symm (kahlerVolume ω) := by
    unfold kahlerVolume
    refine sSup_le ?_
    rintro _ ⟨c,rfl⟩
    have h := push_mono k.e.symm (patch_le ω (move k c))
    rw [← move_volume k hk c, cancel_push] at h
    exact h
  apply le_antisymm
  · exact (push_mono k.e hle).trans (le_of_eq (cancel_push k.e.symm _))
  · unfold kahlerVolume
    refine sSup_le ?_
    rintro _ ⟨c,rfl⟩
    let ki : Bihol n Y := ⟨k.e.symm, k.invHol, k.hol⟩
    have h := push_mono k.e (patch_le ω (move ki c))
    have he : move k (move ki c) = c := by
      refine Patch.ext rfl ?_
      funext z
      exact k.e.apply_symm_apply (c.param z)
    rw [move_volume k hk, he] at h
    exact h

end ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

end
