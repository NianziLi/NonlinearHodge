import NonlinearBKNMorphism.Analysis.Integration.ProjectedBalance
import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas
import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak closedness of the projected bivector

Contract the source bivector with the differential of a coordinate on
the base. Multiplication by a compactly supported base test function
gives a global vector field, including across the boundary of the
coordinate chart. Stokes on the source gives weak closedness of the
pushed column. Smoothness then upgrades it to pointwise closedness.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionClosed

open MeasureTheory Filter Set Coupling.Global
open scoped Topology Manifold ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace E X]
    {μ : Measure X} {ν : Measure E} {n : ℕ}
    {T : VolumeAtlas μ ν} (g : Balanced T n) (hT : T.Regular)

section Local

variable (U W : X → Fin n → E)
    (hv : ∀ i x, x ∈ (T.patch i).chart.source → ∀ r,
      g.v i x r = D E E (T.patch i).chart x (U x r))
    (hw : ∀ i x, x ∈ (T.patch i).chart.source → ∀ r,
      g.w i x r = D E E (T.patch i).chart x (W x r))
    {O : Set X} (ho : IsOpen O)
    {a p : X → ℝ}
    (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ a O)
    (hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ p O)

def bracket (U W : X → Fin n → E) (a p : X → ℝ) (x : X) : ℝ :=
  ∑ r, (D E ℝ a x (U x r) * D E ℝ p x (W x r) -
    D E ℝ a x (W x r) * D E ℝ p x (U x r))

private def field (U W : X → Fin n → E) (a p : X → ℝ) (x : X) :
    TangentSpace 𝓘(ℝ,E) x :=
  a x • ∑ r, (D E ℝ p x (W x r) • U x r - D E ℝ p x (U x r) • W x r)

include hT ho hp in
private theorem local_smooth (i : Fin T.count) (y : E) (hy : y ∈ (T.patch i).chart.target)
    (hx : (T.patch i).chart.symm y ∈ O) :
    ContDiffAt ℝ 2 (p ∘ (T.patch i).chart.symm) y := by
  have h := (hT.inverse i).contMDiffAt ((T.patch i).chart.open_target.mem_nhds hy)
  exact (contMDiffAt_iff_contDiffAt.mp
    ((hp.contMDiffAt (ho.mem_nhds hx)).comp y h)).of_le (by simp)

include hT ho hp in
private theorem local_derivative (i : Fin T.count) (x : X)
    (hx : x ∈ (T.patch i).chart.source) (hx' : x ∈ O) (v : E) :
    fderiv ℝ (p ∘ (T.patch i).chart.symm) ((T.patch i).chart x)
      (D E E (T.patch i).chart x v) = D E ℝ p x v := by
  let c := (T.patch i).chart
  have h : (p ∘ c.symm) ∘ c =ᶠ[𝓝 x] p :=
    (c.open_source.eventually_mem hx).mono fun _ hz => congrArg p (c.left_inv hz)
  have hd := h.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ))
  have hs := local_smooth hT ho hp i _ (c.map_source hx)
    (show c.symm (c x) ∈ O by rwa [c.left_inv hx])
  rw [mfderiv_comp _ (hs.differentiableAt (by decide)).mdifferentiableAt (T.chart_diff i x hx),
    mfderiv_eq_fderiv] at hd
  exact DFunLike.congr_fun hd v

variable [FiniteDimensional ℝ E]

include hT hv hw ho hp in
private theorem weighted_field (i : Fin T.count) (j : Fin T.dim) (y : E)
    (hy : y ∈ (T.patch i).chart.target) (hx : (T.patch i).chart.symm y ∈ O) :
    T.weighted (field U W a p) i j y = a ((T.patch i).chart.symm y) *
      g.gradientColumn i (p ∘ (T.patch i).chart.symm) j y := by
  let x := (T.patch i).chart.symm y
  have h : x ∈ (T.patch i).chart.source := (T.patch i).chart.map_target hy
  have he : (T.patch i).chart x = y := (T.patch i).chart.right_inv hy
  let c := (T.basis.coord j).toContinuousLinearMap
  let L := fderiv ℝ (p ∘ (T.patch i).chart.symm) y
  have hk := g.inverse i x h (c.smulRight L)
  rw [he] at hk
  have cb (k : Fin T.dim) : c (T.basis k) = if k = j then 1 else 0 := by
    simp [c, Module.Basis.coord_apply, Finsupp.single_apply]
  have d (v : E) : L (D E E (T.patch i).chart x v) = D E ℝ p x v := by
    unfold L
    rw [← he]
    exact local_derivative hT ho hp i x h hx v
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    cb, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hv i x h, hw i x h, d] at hk
  rw [← he, ← mul_right_inj' ((T.patch i).positive x h).ne', T.evaluated _ _ _ _ h,he]
  change c (D E E (T.patch i).chart x (field U W a p x)) =
    (T.patch i).jac x * (a x * ∑ l, g.D i j l y * L (T.basis l))
  rw [mul_left_comm,hk]
  change c (D E E (T.patch i).chart x (a x •
    ∑ r, (D E ℝ p x (W x r) • U x r - D E ℝ p x (U x r) • W x r))) = _
  simp only [map_smul, map_sum, map_sub, smul_eq_mul, mul_comm]

include hT hv hw ho hp in
private theorem weighted_germ (i : Fin T.count) (j : Fin T.dim) {y : E}
    (hy : y ∈ (T.patch i).chart.target) (hx : (T.patch i).chart.symm y ∈ O) :
    T.weighted (field U W a p) i j =ᶠ[𝓝 y]
      (fun z => a ((T.patch i).chart.symm z) *
        g.gradientColumn i (p ∘ (T.patch i).chart.symm) j z) := by
  filter_upwards [(T.patch i).chart.open_target.eventually_mem hy,
    ((T.patch i).chart.continuousAt_symm hy).preimage_mem_nhds (ho.mem_nhds hx)] with z hz h
  exact weighted_field g hT U W hv hw ho hp i j z hz h

omit [FiniteDimensional ℝ E] in
private theorem weighted_off (hs : tsupport a ⊆ O)
    (i : Fin T.count) (j : Fin T.dim) {y : E} (hy : y ∈ (T.patch i).chart.target)
    (hx : (T.patch i).chart.symm y ∉ O) :
    T.weighted (field U W a p) i j =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
  have h := notMem_tsupport_iff_eventuallyEq.mp
    (show (T.patch i).chart.symm y ∉ tsupport a from fun t => hx (hs t))
  filter_upwards [h.comp_tendsto ((T.patch i).chart.continuousAt_symm hy)] with z hz
  change a ((T.patch i).chart.symm z) = 0 at hz
  have hf : field U W a p ((T.patch i).chart.symm z) = 0 := by
    unfold field
    rw [hz]
    exact zero_smul _ _
  simp [VolumeAtlas.weighted,VolumeAtlas.coordVector,hf]

include hT hv hw ho ha hp in
private theorem divergence_on (i : Fin T.count) (x : X) (hx : x ∈ (T.patch i).chart.source)
    (hx' : x ∈ O) : T.divIn (field U W a p) i x = bracket U W a p x := by
  let y := (T.patch i).chart x
  have hy : y ∈ (T.patch i).chart.target := (T.patch i).chart.map_source hx
  have he : (T.patch i).chart.symm y ∈ O := by
    rwa [show (T.patch i).chart.symm y = x from (T.patch i).chart.left_inv hx]
  let F := a ∘ (T.patch i).chart.symm
  let G := p ∘ (T.patch i).chart.symm
  let dF := fderiv ℝ F y
  let dG := fderiv ℝ G y
  have hF := (local_smooth hT ho ha i y hy he).differentiableAt (by decide)
  have hG := local_smooth hT ho hp i y hy he
  have diff (j) : fderiv ℝ (T.weighted (field U W a p) i j) y (T.basis j) =
      F y * fderiv ℝ (g.gradientColumn i G j) y (T.basis j) +
        g.gradientColumn i G j y * dF (T.basis j) := by
    have h := hF.hasFDerivAt.mul
      ((g.gradientColumn_smooth i _ j hy hG).differentiableAt one_ne_zero).hasFDerivAt
    rw [(h.congr_of_eventuallyEq (weighted_germ g hT U W hv hw ho hp i j hy he)).fderiv]
    rfl
  have sum (j) : g.gradientColumn i G j y * dF (T.basis j) =
      ∑ l, g.D i j l y * dF.smulRight dG (T.basis j) (T.basis l) := by
    rw [Balanced.gradientColumn,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    change g.D i j l y * dG (T.basis l) * dF (T.basis j) =
      g.D i j l y * (dF (T.basis j) * dG (T.basis l))
    rw [mul_assoc, mul_comm (dG _)]
  change (T.patch i).jac x * (∑ j, fderiv ℝ (T.weighted (field U W a p) i j) y (T.basis j)) = _
  simp only [diff,Finset.sum_add_distrib,← Finset.mul_sum,g.gradientColumn_closed i G hy hG,
    mul_zero,zero_add,sum]
  rw [g.inverse i x hx (dF.smulRight dG)]
  simp only [bracket,ContinuousLinearMap.smulRight_apply, smul_apply,smul_eq_mul,
    hv i x hx,hw i x hx,dF,dG,F,G,y,local_derivative hT ho ha i x hx hx',
    local_derivative hT ho hp i x hx hx']

include hT hv hw ho ha hp in
/-- The bracket of two functions integrates to zero if the first
is supported in the open set where both functions are smooth. -/
theorem bracket_stokes [BorelSpace E] [ν.IsAddHaarMeasure]
    (hs : tsupport a ⊆ O) :
    (∫ x, O.indicator (bracket U W a p) x ∂μ) = 0 := by
  have hd : T.HasDivergence (field U W a p) (O.indicator (bracket U W a p)) := by
    constructor
    · intro i j y hy
      by_cases hx : (T.patch i).chart.symm y ∈ O
      · refine ContDiffAt.congr_of_eventuallyEq ?_ (weighted_germ g hT U W hv hw ho hp i j hy hx)
        exact ((local_smooth hT ho ha i y hy hx).of_le (by decide)).mul
          (g.gradientColumn_smooth i _ j hy (local_smooth hT ho hp i y hy hx))
      · exact contDiffAt_const.congr_of_eventuallyEq (weighted_off U W hs i j hy hx)
    intro i x hx
    by_cases h : x ∈ O
    · rw [indicator_of_mem h]
      exact (divergence_on g hT U W hv hw ho ha hp i x hx h).symm
    rw [indicator_of_notMem h,VolumeAtlas.divIn]
    have ho' : (T.patch i).chart.symm ((T.patch i).chart x) ∉ O := by
      rwa [(T.patch i).chart.left_inv hx]
    have hz (j) := (weighted_off U W (p := p) hs i j ((T.patch i).chart.map_source hx) ho').fderiv_eq
      (𝕜 := ℝ)
    simp [hz]
  exact hd.stokes.2

end Local

section Weak

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
    [BorelSpace B] [FiniteDimensional ℝ B] (τ : Measure B) [τ.IsAddHaarMeasure]
    {Y : Set B}

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
/-- A smooth local coefficient multiplying a compactly supported test. -/
theorem test_integrable {φ d : B → ℝ}
    (hc : ∀ y ∈ Y, ContinuousAt d y) (hφ : Continuous φ)
    (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ Y) :
    Integrable (fun y => φ y * d y) τ := by
  have h : Continuous (fun y => φ y * d y) := by
    apply continuous_of_tsupport
    intro y hy
    exact hφ.continuousAt.mul (hc _ (ht (tsupport_mul_subset_left hy)))
  exact h.integrable_of_hasCompactSupport hk.mul_right

private theorem by_parts {φ d : B → ℝ}
    (hd : ∀ y ∈ Y, ContDiffAt ℝ ∞ d y)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ Y)
    (v : B) :
    (∫ y, φ y * fderiv ℝ d y v ∂τ) = -(∫ y, fderiv ℝ φ y v * d y ∂τ) := by
  have h₁ := test_integrable τ (fun y hy =>
    ((hd y hy).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := v)))
    hφ.continuous hk ht
  have h₂ := test_integrable τ (fun y hy => (hd y hy).continuousAt)
    ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
    (hk.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ _).trans ht)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁
    (test_integrable τ (fun y hy => (hd y hy).continuousAt) hφ.continuous hk ht)
    (fun y _ => hφ.differentiable (by simp) y)
    (fun y hy => (hd y (ht hy)).differentiableAt (by simp))

theorem weak_zero {d : B → ℝ} (ho : IsOpen Y)
    (hc : ∀ y ∈ Y, ContinuousAt d y)
    (test : ∀ φ : B → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Y →
      (∫ y, φ y * d y ∂τ) = 0) (y : B) (hy : y ∈ Y) : d y = 0 := by
  have c : ContinuousOn d Y := fun b hb => (hc b hb).continuousWithinAt
  have h := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (c.locallyIntegrableOn (μ := τ) ho.measurableSet) test
  exact Measure.eqOn_open_of_ae_eq (g := fun _ => 0) ((ae_restrict_iff' ho.measurableSet).mpr h) ho c continuousOn_const hy

theorem weak_closed {m : ℕ} (b : Fin m → B) (ho : IsOpen Y)
    (d : Fin m → B → ℝ)
    (hd : ∀ j y, y ∈ Y → ContDiffAt ℝ ∞ (d j) y)
    (test : ∀ φ : B → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Y →
      ∑ j, (∫ y, fderiv ℝ φ y (b j) * d j y ∂τ) = 0)
    (y : B) (hy : y ∈ Y) :
    ∑ j, fderiv ℝ (d j) y (b j) = 0 := by
  have hc (j z) (hz : z ∈ Y) : ContinuousAt (fun u => fderiv ℝ (d j) u (b j)) z :=
    ((hd j z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  refine weak_zero τ (d := fun z => ∑ j, fderiv ℝ (d j) z (b j)) ho
    (fun z hz => tendsto_finsetSum _ (fun j _ => hc j z hz)) ?_ y hy
  intro φ hφ hk ht
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => test_integrable τ (hc j) hφ.continuous hk ht)]
  simp_rw [by_parts τ (hd _) hφ hk ht,Finset.sum_neg_distrib,test φ hφ hk ht,neg_zero]

end Weak

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {σ : Measure S} {τ : Measure B} (A : VolumeAtlas σ τ)
    (hA : A.Regular)
    (f : X → S) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f)
    (U W : X → Fin n → E)
    (hv : ∀ i x, x ∈ (T.patch i).chart.source → ∀ r,
      g.v i x r = D E E (T.patch i).chart x (U x r))
    (hw : ∀ i x, x ∈ (T.patch i).chart.source → ∀ r,
      g.w i x r = D E E (T.patch i).chart x (W x r))
    (i : Fin A.count)

def projected (x : X) (r : Fin n) :=
  D E B ((A.patch i).chart ∘ f) x (U x r)

def coef (j l : Fin A.dim) (x : X) : ℝ :=
  ∑ r, (A.basis.repr (projected A f U i x r) j * A.basis.repr (projected A f W i x r) l -
    A.basis.repr (projected A f W i x r) j * A.basis.repr (projected A f U i x r) l)

private def lifted (φ : B → ℝ) :=
  (f ⁻¹' (A.patch i).chart.source).indicator (φ ∘ (A.patch i).chart ∘ f)

include hf in
omit [MeasurableSpace E] [MeasurableSpace X] in
private theorem lifted_support [T2Space S] {φ : B → ℝ}
    (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ (A.patch i).chart.target) :
    tsupport (lifted A f i φ) ⊆ f ⁻¹' (A.patch i).chart.source := by
  let c := (A.patch i).chart
  have hc : IsCompact (c.symm '' tsupport φ) :=
    IsCompact.image_of_continuousOn hk (c.symm.continuousOn.mono ht)
  have h : tsupport (lifted A f i φ) ⊆ f ⁻¹' (c.symm '' tsupport φ) := by
    refine closure_minimal ?_ (hc.isClosed.preimage hf.continuous)
    intro x hx
    have hn : lifted A f i φ x ≠ 0 := hx
    by_cases h : x ∈ f ⁻¹' c.source
    · rw [lifted,indicator_of_mem h] at hn
      exact ⟨c (f x),subset_tsupport _ hn,c.left_inv h⟩
    · exact (hn (indicator_of_notMem h _)).elim
  intro x hx
  obtain ⟨z,hz,he⟩ := h hx
  exact show f x ∈ c.source from he ▸ c.map_target (ht hz)

include hA hf in
omit [MeasurableSpace E] [MeasurableSpace X] in
private theorem lifted_smooth {φ : B → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ (lifted A f i φ) (f ⁻¹' (A.patch i).chart.source) := by
  have h := (hA.forward i).comp hf.contMDiffOn (Set.Subset.refl _)
  exact (hφ.contMDiff.comp_contMDiffOn h).congr (fun _ hx => indicator_of_mem hx _)

include hf in
omit [MeasurableSpace E] [MeasurableSpace X] in
private theorem lifted_deriv {φ : B → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x : X} (hx : x ∈ f ⁻¹' (A.patch i).chart.source) (v : E) :
    D E ℝ (lifted A f i φ) x v =
      fderiv ℝ φ ((A.patch i).chart (f x)) (D E B ((A.patch i).chart ∘ f) x v) := by
  have he : lifted A f i φ =ᶠ[𝓝 x] φ ∘ (A.patch i).chart ∘ f :=
    (((A.patch i).chart.open_source.preimage hf.continuous).eventually_mem hx).mono
      fun _ h => indicator_of_mem h _
  have h := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ))
  rw [mfderiv_comp x (hφ.differentiable (by simp) _).mdifferentiableAt
    ((A.chart_diff i _ hx).comp x (hf.mdifferentiable (by simp) x)),mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

variable [FiniteDimensional ℝ B]

include hf in
omit [MeasurableSpace E] [MeasurableSpace X] in
private theorem bracket_coef {φ : B → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (l : Fin A.dim) {x : X} (hx : x ∈ f ⁻¹' (A.patch i).chart.source) :
    bracket U W (lifted A f i φ) (lifted A f i (A.basis.coord l).toContinuousLinearMap) x =
      ∑ j, fderiv ℝ φ ((A.patch i).chart (f x)) (A.basis j) * coef A f U W i j l x := by
  let z := (A.patch i).chart (f x)
  let c := (A.basis.coord l).toContinuousLinearMap
  have h : ContDiff ℝ ∞ c := c.contDiff
  have d (w : E) : D E ℝ (lifted A f i c) x w =
      A.basis.repr (D E B ((A.patch i).chart ∘ f) x w) l := by
    rw [lifted_deriv A f hf i h hx,c.fderiv]
    rfl
  have expand (v : B) :
      fderiv ℝ φ z v = ∑ j, fderiv ℝ φ z (A.basis j) * A.basis.repr v j := by
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using!
      (congrArg (fderiv ℝ φ z) (A.basis.sum_repr v)).symm
  simp only [coef,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold bracket
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lifted_deriv A f hf i hφ hx, lifted_deriv A f hf i hφ hx, d, d, expand, expand]
  simp only [Finset.sum_mul,← Finset.sum_sub_distrib,mul_sub,mul_assoc,projected,z]

variable [T2Space S] [FiniteDimensional ℝ E] [BorelSpace E] [BorelSpace B]
    [ν.IsAddHaarMeasure] [τ.IsAddHaarMeasure]

include hT hA hf hv hw in
/-- Given an integral representation against scalar tests in a base
chart, the divergence-free columns of the source project to
divergence-free columns on that chart. -/
theorem closed (l : Fin A.dim) (Di : Fin A.dim → B → ℝ)
    (hd : ∀ j b, b ∈ (A.patch i).chart.target → ContDiffAt ℝ ∞ (Di j) b)
    (ht : ∀ j (ψ : B → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (A.patch i).chart.target →
      Integrable ((f ⁻¹' (A.patch i).chart.source).indicator
        (fun x => ψ ((A.patch i).chart (f x)) * coef A f U W i j l x)) μ ∧
      (∫ b, ψ b * Di j b ∂τ) =
        ∫ x, (f ⁻¹' (A.patch i).chart.source).indicator
          (fun x => ψ ((A.patch i).chart (f x)) * coef A f U W i j l x) x ∂μ)
    (b : B) (hb : b ∈ (A.patch i).chart.target) :
    ∑ j, fderiv ℝ (Di j) b (A.basis j) = 0 := by
  refine weak_closed τ A.basis (A.patch i).chart.open_target Di hd ?_ b hb
  intro φ hφ hk hs
  let ψ (j : Fin A.dim) (y : B) := fderiv ℝ φ y (A.basis j)
  let c := (A.basis.coord l).toContinuousLinearMap
  let O := f ⁻¹' (A.patch i).chart.source
  let F (j : Fin A.dim) := O.indicator
    (fun x => ψ j ((A.patch i).chart (f x)) * coef A f U W i j l x)
  have smooth (j) : ContDiff ℝ ∞ (ψ j) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have h (j) := ht j (ψ j) (smooth j) (hk.fderiv_apply ℝ (A.basis j))
    ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have eq : (fun x => ∑ j, F j x) =
      O.indicator (bracket U W (lifted A f i φ) (lifted A f i c)) := by
    funext x
    by_cases hx : x ∈ O
    · simp only [F,indicator_of_mem hx]
      exact (bracket_coef A f hf U W i hφ l hx).symm
    · simp [F,indicator_of_notMem hx]
  have hi (j) : Integrable (F j) μ := (h j).1
  refine (Finset.sum_congr rfl (fun j _ => (h j).2)).trans ?_
  change (∑ j, ∫ x, F j x ∂μ) = 0
  rw [← integral_finsetSum _ (fun j _ => hi j),eq]
  exact bracket_stokes g hT U W hv hw
    ((A.patch i).chart.open_source.preimage hf.continuous)
    (lifted_smooth A hA f hf i hφ) (lifted_smooth A hA f hf i c.contDiff)
    (lifted_support A f hf i hk hs)

end NonlinearBKNMorphism.Bochner.SubmersionClosed
