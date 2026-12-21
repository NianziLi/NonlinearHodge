import NonlinearBKNMorphism.Analysis.Schwarz.CotangentTrace
import NonlinearBKNMorphism.Analysis.Schwarz.VariationEnergy
import NonlinearBKNMorphism.Analysis.Schwarz.VariationGauge
import NonlinearBKNMorphism.Analysis.Schwarz.ParallelFrame
import NonlinearBKNMorphism.Analysis.Schwarz.RawParallel

/-!
# Moving the centre of the metric on a raw chart

A single curve can run through any one chosen chart. Curvature tests
are performed in the preferred chart of each of its points. This
module relates the two charts by a holomorphic tangent frame and
computes the derivative of that frame.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

def point (s : S) (p : Model B) : S :=
  (chartAt B s).symm ((unitary Ω hΩ s).symm p)

def move (s t : S) : Model B → Model B :=
  position Ω hΩ t ∘ point Ω hΩ s

variable (s : S) {p : Model B} (hp : (unitary Ω hΩ s).symm p ∈ (chartAt B s).target)

include hp in
theorem point_tendsto :
    Tendsto (point Ω hΩ s) (𝓝 p) (𝓝 (point Ω hΩ s p)) :=
  ((chartAt B s).continuousAt_symm hp).tendsto.comp (unitary Ω hΩ s).symm.continuousAt.tendsto

include hp in
theorem move_chain {t : S} (ht : point Ω hΩ s p ∈ (chartAt B t).source) :
    HasFDerivAt (move Ω hΩ s t)
      ((unitary Ω hΩ t).toContinuousLinearMap.comp
        ((chartD t (point Ω hΩ s p)).comp
          ((backD s ((unitary Ω hΩ s).symm p)).comp
            (unitary Ω hΩ s).symm.toContinuousLinearMap))) p := by
  let x := (unitary Ω hΩ s).symm p
  let w := chartAt B t ∘ (chartAt B s).symm
  have hw : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) w x :=
    (chart_hol t ht).comp x (symm_hol s hp)
  have he := mfderiv_comp x (chart_hol t ht) (symm_hol s hp)
  rw [mfderiv_eq_fderiv] at he
  have hf := (mdifferentiableAt_iff_differentiableAt.mp hw).hasFDerivAt
  have hdx : fderiv ℂ w x = (chartD t (point Ω hΩ s p)).comp (backD s x) := by
    apply ContinuousLinearMap.ext
    exact fun v => DFunLike.congr_fun he v
  rw [hdx] at hf
  have hc := hf.comp p (f := (unitary Ω hΩ s).symm) (unitary Ω hΩ s).symm.hasFDerivAt
  exact (unitary Ω hΩ t).hasFDerivAt.comp p hc

include hp in
theorem move_smooth :
    ContDiffAt ℂ 3 (move Ω hΩ s (point Ω hΩ s p)) p := by
  let t := point Ω hΩ s p
  have hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (move Ω hΩ s t) z := by
    filter_upwards [(unitary Ω hΩ s).symm.continuousAt.preimage_mem_nhds
      ((chartAt B s).open_target.mem_nhds hp),
      (point_tendsto Ω hΩ s hp).eventually ((chartAt B t).open_source.mem_nhds
        (mem_chart_source B t))] with z hz ht
    exact (move_chain Ω hΩ s hz ht).differentiableAt
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hd
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ (move Ω hΩ s t) U from
      fun x h => (show DifferentiableAt ℂ _ _ from hU h).differentiableWithinAt)
  exact (ha _ hx).contDiffAt

def movingFrame (p : Model B) : Model B → Model B →L[ℂ] Model B :=
  let t := point Ω hΩ s p
  change (rawMetric Ω hΩ t) (move Ω hΩ s t) p

def movingGram (p : Model B) : Model B → Model B →L[ℂ] Model B :=
  let t := point Ω hΩ s p
  canonicalG Ω hΩ t ∘ move Ω hΩ s t

include hp in
theorem movingFrame_center (v : Model B) :
    movingFrame Ω hΩ s p p v = rawMap Ω hΩ s p v := by
  let t := point Ω hΩ s p
  change (change (rawMetric Ω hΩ t) (move Ω hΩ s t) p p) v = _
  rw [change_center, (move_chain Ω hΩ s hp (mem_chart_source B t)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, t, chartD_center]
  rfl

include hp in
theorem movingFrame_smooth : ContDiffAt ℂ 2 (movingFrame Ω hΩ s p) p :=
  change_smooth (move_smooth Ω hΩ s hp)

include hp in
theorem movingFrame_symmetric (hd : Subfibrations.ClosedTwo Ω) (v w : Model B) :
    fderiv ℂ (movingFrame Ω hΩ s p) p v w =
      fderiv ℂ (movingFrame Ω hΩ s p) p w v :=
  change_symmetric (move_smooth Ω hΩ s hp)
    (ChernLu.Normal.rawMetric_smooth Ω hΩ (point Ω hΩ s p))
    (rawMetric_center Ω hΩ _)
    (Eventually.of_forall (rawMetric_star Ω hΩ _)) (Kahler.rawMetric_closed Ω hΩ hd _) v w

include hp in
theorem movingGram_flat :
    HasFDerivAt (movingGram Ω hΩ s p)
      (0 : Model B →L[ℝ] Model B →L[ℂ] Model B) p := by
  let t := point Ω hΩ s p
  have hz := ((move_smooth Ω hΩ s hp).differentiableAt (by norm_num)).hasFDerivAt
  have h := (canonicalG_jet Ω hΩ t).comp p (f := move Ω hΩ s t) (hz.restrictScalars ℝ)
  rw [ContinuousLinearMap.zero_comp] at h
  exact h

include hp in
theorem movingGram_eq :
    ∀ᶠ z in 𝓝 p, rawMetric Ω hΩ s z =
      star (movingFrame Ω hΩ s p z) * movingGram Ω hΩ s p z * movingFrame Ω hΩ s p z := by
  let t := point Ω hΩ s p
  have h := point_tendsto Ω hΩ s hp
  filter_upwards [(unitary Ω hΩ s).symm.continuousAt.preimage_mem_nhds
    ((chartAt B s).open_target.mem_nhds hp),
    h.eventually ((chartAt B t).open_source.mem_nhds (mem_chart_source B t)),
    h.eventually (canonical_gram Ω hΩ t)] with z hz ht he
  apply gram_operator
  intro a b
  change inner ℂ (ContinuousLinearMap.adjoint (rawMap Ω hΩ s z) (rawMap Ω hΩ s z a)) b = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hz' := (move_chain Ω hΩ s hz ht).fderiv
  let D := fun v => backD s ((unitary Ω hΩ s).symm z) ((unitary Ω hΩ s).symm v)
  change _ = inner ℂ (movingGram Ω hΩ s p z (change (rawMetric Ω hΩ t) (move Ω hΩ s t) p z a))
    (change (rawMetric Ω hΩ t) (move Ω hΩ s t) p z b)
  rw [change, hz']
  exact (he (D a) (D b)).symm

include hp in
theorem movingFrame_symbol (v w : Model B) :
    movingFrame Ω hΩ s p p (chernSymbol (rawMetric Ω hΩ s) p v w) =
      fderiv ℂ (movingFrame Ω hΩ s p) p v w := by
  have hu := Schwarz.rawMetric_isUnit Ω hΩ s hp
  exact symbol_change (movingGram_flat Ω hΩ s hp)
    (canonicalG_center Ω hΩ (point Ω hΩ s p))
    ((movingFrame_smooth Ω hΩ s hp).differentiableAt (by simp))
    (movingGram_eq Ω hΩ s hp) hu v w _ (chernSymbol_spec hu v w)

include hp in
theorem movingFrame_variation (hd : Subfibrations.ClosedTwo Ω)
    {γ u : ℂ → Model B} (hγ : DifferentiableAt ℂ γ 0) (hu : DifferentiableAt ℂ u 0)
    (h0 : γ 0 = p) (a : Model B)
    (ha : deriv u 0 + chernSymbol (rawMetric Ω hΩ s) p (u 0) (deriv γ 0) = a) :
    deriv (fun z => movingFrame Ω hΩ s p (γ z) (u z)) 0 = rawMap Ω hΩ s p a := by
  let T := movingFrame Ω hΩ s p
  have ht : DifferentiableAt ℂ T (γ 0) := by
    rw [h0]
    exact (movingFrame_smooth Ω hΩ s hp).differentiableAt (by simp)
  have h := (ht.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).clm_apply hu.hasDerivAt
  refine h.deriv.trans ?_
  rw [add_comm]
  change T (γ 0) (deriv u 0) + fderiv ℂ T (γ 0) (deriv γ 0) (u 0) = _
  unfold T
  rw [h0, movingFrame_symmetric Ω hΩ s hp hd, ← movingFrame_symbol Ω hΩ s hp,
    ← map_add, ha, movingFrame_center Ω hΩ s hp]

section Variation

/-!
# Trace estimate for holomorphic variations of velocities

The two real derivatives of a complex variation of the squared
speed can be traced in any unitary frame. This converts the given
cotangent lower bound directly to the uniform upper bound needed
for the distance argument on a complete Kähler base.
-/

theorem raw_inner (s : S) (p v w : Model B) :
    inner ℂ (rawMetric Ω hΩ s p v) w = inner ℂ (rawMap Ω hΩ s p v) (rawMap Ω hΩ s p w) :=
  by
    change inner ℂ (ContinuousLinearMap.adjoint (rawMap Ω hΩ s p) (rawMap Ω hΩ s p v)) w = _
    rw [ContinuousLinearMap.adjoint_inner_left]

set_option maxHeartbeats 500000 in
theorem variation_formula (hd : Subfibrations.ClosedTwo Ω)
    (s : S) {p : Model B} (hp : (unitary Ω hΩ s).symm p ∈ (chartAt B s).target)
    {γ u : ℂ → Model B} (hγ : ContDiffAt ℂ 2 γ 0) (hu : ContDiffAt ℂ 2 u 0)
    (h0 : γ 0 = p) (a : Model B)
    (ha : deriv u 0 + chernSymbol (rawMetric Ω hΩ s) p (u 0) (deriv γ 0) = a) :
    complexLaplacian (fun z =>
      (inner ℂ (rawMetric Ω hΩ s (γ z) (u z)) (u z)).re) =
      4 * ‖rawMap Ω hΩ s p a‖ ^ 2 +
        2 * FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) (point Ω hΩ s p)
          (rawMap Ω hΩ s p (deriv γ 0)) (rawMap Ω hΩ s p (u 0)) := by
  let t := point Ω hΩ s p
  let f := move Ω hΩ s t
  let T := movingFrame Ω hΩ s p
  let b := fun z => T (γ z) (u z)
  let G := (canonicalFiber Ω hΩ).G t
  have hg : ContDiffAt ℂ 2 f p := (move_smooth Ω hΩ s hp).of_le (by norm_num)
  have hb : ContDiffAt ℂ 2 b 0 := by
    have ht : ContDiffAt ℂ 2 T (γ 0) := by rw [h0]; exact movingFrame_smooth Ω hΩ s hp
    exact (ht.comp _ hγ).clm_apply hu
  have hf : ContDiffAt ℂ 2 (f ∘ γ) 0 :=
    (show ContDiffAt ℂ 2 f (γ 0) by rw [h0]; exact hg).comp _ hγ
  have hcen : (f ∘ γ) 0 = position Ω hΩ t t := by rw [Function.comp_apply, h0]; rfl
  have hn : NormalAt G ((f ∘ γ) 0) := by rw [hcen]; exact (canonicalFiber Ω hΩ).normal t
  have he : (fun z => (inner ℂ (rawMetric Ω hΩ s (γ z) (u z)) (u z)).re) =ᶠ[𝓝 0]
      fun z => (inner ℂ (G ((f ∘ γ) z) (b z)) (b z)).re := by
    have ht : Tendsto γ (𝓝 0) (𝓝 p) := h0 ▸ hγ.continuousAt.tendsto
    filter_upwards [ht.eventually (movingGram_eq Ω hΩ s hp)] with z hz
    rw [hz]
    change (inner ℂ (ContinuousLinearMap.adjoint (T (γ z)) (G ((f ∘ γ) z) (b z))) (u z)).re = _
    rw [ContinuousLinearMap.adjoint_inner_left]
  have db : deriv b 0 = rawMap Ω hΩ s p a :=
    movingFrame_variation Ω hΩ s hp hd (hγ.differentiableAt (by simp))
      (hu.differentiableAt (by simp)) h0 a ha
  have b₀ : b 0 = rawMap Ω hΩ s p (u 0) := by
    unfold b T
    rw [h0, movingFrame_center Ω hΩ s hp]
  have df : deriv (f ∘ γ) 0 = rawMap Ω hΩ s p (deriv γ 0) := by
    have hw : DifferentiableAt ℂ f (γ 0) := by rw [h0]; exact hg.differentiableAt (by simp)
    rw [(hw.hasFDerivAt.comp_hasDerivAt _ (hγ.differentiableAt (by simp)).hasDerivAt).deriv, h0]
    have h := movingFrame_center Ω hΩ s hp (deriv γ 0)
    change (change (rawMetric Ω hΩ t) f p p) (deriv γ 0) = _ at h
    rw [change_center] at h
    exact h
  rw [complexLaplacian_congr he, complexLaplacian_energy hf hb hn, db, df, b₀, hcen]
  rfl

set_option maxHeartbeats 500000 in
theorem variation_bound {μ : ℝ} (hb : cotangentBound Ω hΩ μ)
    (hd : Subfibrations.ClosedTwo Ω) (s : S) {p : Model B}
    (hp : (unitary Ω hΩ s).symm p ∈ (chartAt B s).target)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι = Module.finrank ℂ B)
    (P : ι → Model B) (hP : ∀ i j, inner ℂ (rawMetric Ω hΩ s p (P i)) (P j) =
      if i = j then 1 else 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (v : Model B) (γ u : ι → ℂ → Model B)
    (hγ : ∀ i, ContDiffAt ℂ 2 (γ i) 0) (hu : ∀ i, ContDiffAt ℂ 2 (u i) 0)
    (h₀ : ∀ i, γ i 0 = p) (hv : ∀ i, u i 0 = v)
    (h₁ : ∀ i, deriv (γ i) 0 = (t : ℂ) • P i)
    (h₂ : ∀ i, deriv (u i) 0 + chernSymbol (rawMetric Ω hΩ s) p v ((t : ℂ) • P i) = P i) :
    (∑ i, complexLaplacian (fun z =>
      (inner ℂ (rawMetric Ω hΩ s (γ i z) (u i z)) (u i z)).re)) ≤
      (4 * (Fintype.card ι : ℝ) + 2 * |μ|) * (1 + (inner ℂ (rawMetric Ω hΩ s p v) v).re) := by
  let e := fun i => rawMap Ω hΩ s p (P i)
  have ho : Orthonormal ℂ e :=
    orthonormal_iff_ite.mpr fun i j => (raw_inner Ω hΩ s p (P i) (P j)).symm.trans (hP i j)
  have hdim : Fintype.card ι = Module.finrank ℂ (Model B) := by
    rw [hn]
    simp [Model]
  let E := OrthonormalBasis.mk ho
    (ge_of_eq (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hdim))
  have hbase : ⇑E = e := OrthonormalBasis.coe_mk _ _
  let b := rawMap Ω hΩ s p v
  let K := FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) (point Ω hΩ s p)
  have he (i : ι) : complexLaplacian (fun z =>
      (inner ℂ (rawMetric Ω hΩ s (γ i z) (u i z)) (u i z)).re) =
      4 + 2 * K ((t : ℂ) • E i) b := by
    have ha : deriv (u i) 0 + chernSymbol (rawMetric Ω hΩ s) p (u i 0)
        (deriv (γ i) 0) = P i := by rw [hv, h₁]; exact h₂ i
    rw [variation_formula Ω hΩ hd s hp (hγ i) (hu i) (h₀ i) (P i) ha, h₁, hv, map_smul]
    change 4 * ‖e i‖ ^ 2 + 2 * K ((t : ℂ) • e i) b = _
    rw [hbase, ho.1 i, one_pow, mul_one]
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hs : (inner ℂ b b).re = ‖b‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖b‖ : ℂ) ^ 2).re = _
    rw [← ofReal_pow, ofReal_re]
  rw [raw_inner, hs]
  have hc : (∑ i, K ((t : ℂ) • E i) b) ≤ t ^ 2 * (-μ * ‖b‖ ^ 2) :=
    cotangent_scaled Ω hΩ hb hd _ E b t
  have htr : t ^ 2 * (-μ) ≤ |μ| := by
    calc
      _ ≤ t ^ 2 * |μ| := mul_le_mul_of_nonneg_left (neg_le_abs μ) (sq_nonneg _)
      _ ≤ |μ| := mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)
  rw [← mul_assoc] at hc
  have hu' := hc.trans (mul_le_mul_of_nonneg_right htr (sq_nonneg ‖b‖))
  have hn' : 0 ≤ (Fintype.card ι : ℝ) * ‖b‖ ^ 2 := by positivity
  change _ ≤ _ * (1 + ‖b‖ ^ 2)
  linarith only [hu', hn', abs_nonneg μ]

end Variation

end NonlinearBKNMorphism.ChernLu.Normal
