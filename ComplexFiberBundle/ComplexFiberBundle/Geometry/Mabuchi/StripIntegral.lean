import ComplexFiberBundle.Geometry.Mabuchi.StripKernel
import ComplexFiberBundle.Geometry.Mabuchi.MollificationCutoff

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure] {h D : ℝ}
    {κ : (ℝ × E) → ℝ} {g f : (ℝ × E) → ℝ}

theorem ae_dil {P : ℝ × E → Prop} (hp : 0 < h) (ha : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ y ∂μ, P (dil h y) := by
  rw [ae_iff] at ha ⊢
  have he : {y | ¬ P (dil h y)} ⊆ dil h⁻¹ '' {y | ¬ P y} := by
    intro y hy
    exact ⟨dil h y,hy,(dilHomeo h hp).left_inv y⟩
  apply measure_mono_null he
  rw [Measure.addHaar_image_continuousLinearMap,ha,mul_zero]

theorem ae_sample {P : ℝ × E → Prop} {V : Set (ℝ × E)} (hk : Kernel μ h D κ)
    (ha : ∀ᵐ y ∂μ, y ∈ V → P y) (p : ℝ × E)
    (hv : ∀ y ∈ closedBall (center h p) h, dil h y ∈ V) :
    ∀ᵐ x ∂μ, κ x ≠ 0 → P (dil h (center h p - x)) := by
  filter_upwards [(μ.measurePreserving_sub_left (center h p)).quasiMeasurePreserving.ae
    (ae_dil hk.pos ha)] with x hx hκ
  exact hx (hv _ (mem_closedBall.mpr (LocalRoof.sub_mem_kernel hk hκ _).le))

/-- Formula for a directional contraction of the Hessian. -/
theorem contract_F (hk : Kernel μ h D κ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (p v w : ℝ × E) :
    fderiv ℝ (fderiv ℝ (F μ κ h g)) p v w =
    fderiv ℝ (S μ κ (fderiv ℝ g ∘ dil h)) (center h p)
      (slope h v) ((1-4*h^2)*w.1,w.2) := by
  let m := ContinuousLinearMap.apply ℝ ℝ w
  let l := ContinuousLinearMap.apply ℝ ℝ (((1-4*h^2)*w.1,w.2) : ℝ × E)
  let G := S μ κ (fderiv ℝ g ∘ dil h)
  have hG : DifferentiableAt ℝ G (center h p) :=
    (hk.smooth_S ((hg.continuous_fderiv (by simp)).comp
      (dil (E:=E) h).continuous)).differentiable (by simp) _
  have hf := ((smooth_F hk hg.continuous).contDiffAt (x := p)).fderiv_right
    (m := 1) (by simp)
  have H := m.hasFDerivAt.comp p (hf.differentiableAt (by simp)).hasFDerivAt
  have I := l.hasFDerivAt.comp p (hG.hasFDerivAt.comp p (center_deriv h p))
  have he : m ∘ fderiv ℝ (F μ κ h g) = l ∘ (G ∘ center h) :=
    funext fun q => fderiv_F hk hg hc hk.pos q w
  rw [he] at H
  exact congrArg (fun T => T v) (H.unique I)

/-- The ordinary Hessian of the anisotropic average integrates the
almost everywhere Hessian on the interior of the strip. -/
theorem second_F (hk : Kernel μ h D κ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (p : ℝ × E) {V : Set (ℝ × E)} {L : ℝ≥0}
    (hl : LipschitzOnWith L (fderiv ℝ f) V)
    (ha : ∀ᵐ z ∂μ, z ∈ V → DifferentiableAt ℝ (fderiv ℝ f) z)
    {R : ℝ} (hr : h < R)
    (he : ∀ y ∈ closedBall (center h p) R, dil h y ∈ V ∧ g =ᶠ[𝓝 (dil h y)] f)
    (w : ℝ × E) :
    let v : ℝ × E := ((1-4*h^2)*w.1,w.2)
    let H := fun x => κ x * fderiv ℝ (fderiv ℝ f) (dil h (center h p - x)) v v
    Integrable H μ ∧ fderiv ℝ (fderiv ℝ (F μ κ h g)) p w w = ∫ x, H x ∂μ := by
  intro v H
  let A := fderiv ℝ g ∘ dil h
  let d := dil (E:=E) h
  let b := center h p
  have hA : Continuous A := (hg.continuous_fderiv (by simp)).comp d.continuous
  have hL : LipschitzOnWith (L * ‖d‖₊) A (closedBall b R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have ey : fderiv ℝ g (dil h y) = fderiv ℝ f (dil h y) := (he y hy).2.fderiv_eq
    have ez : fderiv ℝ g (dil h z) = fderiv ℝ f (dil h z) := (he z hz).2.fderiv_eq
    simp only [A,Function.comp_apply,ey,ez,NNReal.coe_mul,coe_nnNorm]
    refine (hl.dist_le_mul _ (he y hy).1 _ (he z hz).1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (d.lipschitzWith.dist_le_mul _ _) L.coe_nonneg
  have hm : ∀ᵐ y ∂μ, y ∈ closedBall b R →
      DifferentiableAt ℝ A y ∧
      fderiv ℝ A y = (fderiv ℝ (fderiv ℝ f) (d y)).comp d := by
    filter_upwards [ae_dil hk.pos ha] with y hy hy'
    obtain ⟨hv,hgf⟩ := he y hy'
    have hh : A =ᶠ[𝓝 y] (fderiv ℝ f ∘ d) :=
      hgf.fderiv.comp_tendsto d.continuous.continuousAt
    have hchain := ((hy hv).hasFDerivAt.comp y d.hasFDerivAt).congr_of_eventuallyEq hh
    exact ⟨hchain.differentiableAt,hchain.fderiv⟩
  obtain ⟨hi,eq⟩ := LocalRoof.kernel_derivative hk hA hr hL
    (hm.mono fun _ hy h => (hy h).1)
  let l := (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ ((ℝ × E) →L[ℝ] ℝ) (slope h w))
  have hcon : (l ∘ (fun t => κ t • fderiv ℝ A (b-t))) =ᵐ[μ] H := by
    filter_upwards [(μ.measurePreserving_sub_left b).quasiMeasurePreserving.ae hm] with x hx
    rw [Function.comp_apply,map_smul,smul_eq_mul]
    by_cases hh : κ x = 0
    · simp only [H,hh,zero_mul]
    rw [(hx (mem_closedBall.mpr ((LocalRoof.sub_mem_kernel hk hh b).trans hr).le)).2]
    change κ x * (fderiv ℝ (fderiv ℝ f) (d (b-x)) (dil h (slope h w)) v) = _
    rw [dil_slope hk.pos]
  refine ⟨(l.integrable_comp hi).congr hcon,?_⟩
  rw [contract_F hk hg hc]
  change l (fderiv ℝ (S μ κ A) b) = _
  rw [eq,← l.integral_comp_comm hi]
  exact integral_congr_ae hcon

end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end
noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure] {h D : ℝ}
    {κ : (ℝ × E) → ℝ} {g f : (ℝ × E) → ℝ}

variable {x : E} {r : ℝ}

/-- The kernel is allowed a larger domain than its support so the
local second-derivative identity also holds on the two end slices. -/
def block (h r : ℝ) (x : E) :=
  Icc (h^2/2) (1-h^2/2) ×ˢ closedBall x (3*r/4)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem block_subset (hp : 0 < h) (hr : 0 < r) :
    block h r x ⊆ Ioo (0:ℝ) 1 ×ˢ ball x r := by
  rintro y ⟨⟨ha,hb⟩,hc⟩
  exact ⟨⟨by linarith [sq_pos_of_pos hp],by linarith [sq_pos_of_pos hp]⟩,
    closedBall_subset_ball (by linarith : 3*r/4 < r) hc⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem center_time (hp : 0 < h) (p : ℝ × E) :
    h * (center h p).1 = 2*h^2+(1-4*h^2)*p.1 := by
  simp only [center]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sample_mem (hp : 0 < h) (hh : h ≤ 1/4) (hs : h ≤ r/8)
    {p : ℝ × E} (hm : p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2))
    {y : ℝ × E} (hy : y ∈ closedBall (center h p) (3*h/2)) :
    dil h y ∈ block h r x := by
  have ha : 0 ≤ 1-4*h^2 := by nlinarith
  have hl := mul_nonneg ha hm.1.1
  have hu := mul_le_of_le_one_right ha hm.1.2
  have hy' := mem_closedBall.mp hy
  rw [Prod.dist_eq] at hy'
  have ht := (max_le_iff.mp hy').1
  rw [Real.dist_eq] at ht
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have hz : dist y.2 p.2 ≤ 3*h/2 := (max_le_iff.mp hy').2
  refine ⟨?_,?_⟩
  · change h^2/2 ≤ h*y.1 ∧ h*y.1 ≤ 1-h^2/2
    constructor
    · linarith only [center_time hp p,hl,mul_le_mul_of_nonneg_left ht₁ hp.le]
    · linarith only [center_time hp p,hu,mul_le_mul_of_nonneg_left ht₂ hp.le]
  · exact mem_closedBall.mpr ((dist_triangle y.2 p.2 x).trans
      (by linarith only [hz,mem_ball.mp hm.2,hs,hp]))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sample_close (hp : 0 < h) {p : ℝ × E} (ht : p.1 ∈ Icc (0:ℝ) 1)
    {y : ℝ × E} (hy : y ∈ closedBall (center h p) h) :
    |(dil h y).1 - p.1| ≤ 3*h^2 ∧ dist (dil h y).2 p.2 ≤ h := by
  rw [mem_closedBall,Prod.dist_eq] at hy
  have ht' := (max_le_iff.mp hy).1
  rw [Real.dist_eq] at ht'
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht'
  refine ⟨?_,(max_le_iff.mp hy).2⟩
  change |h*y.1 - p.1| ≤ 3*h^2
  apply abs_le.mpr
  constructor
  · linarith only [center_time hp p,mul_le_mul_of_nonneg_left ht₁ hp.le,
      mul_le_of_le_one_right (sq_nonneg h) ht.2]
  · linarith only [center_time hp p,mul_le_mul_of_nonneg_left ht₂ hp.le,
      mul_nonneg (sq_nonneg h) ht.1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sample_dist (hp : 0 < h) (hh : h ≤ 1/4)
    {p : ℝ × E} (ht : p.1 ∈ Icc (0:ℝ) 1) {y : ℝ × E} (hy : y ∈ closedBall (center h p) h) :
    dist (dil h y) p ≤ h := by
  obtain ⟨ha,hb⟩ := sample_close hp ht hy
  rw [Prod.dist_eq,Real.dist_eq]
  exact max_le (ha.trans (by nlinarith)) hb

omit [MeasurableSpace E] [BorelSpace E] in
theorem extension_on_block (hr : 0 < r)
    (hd : DifferentiableOn ℝ f (Ioo (0:ℝ) 1 ×ˢ ball x r)) {L : ℝ≥0}
    (hl : LipschitzOnWith L (fderiv ℝ f) (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hp : 0 < h) (hh : h ≤ 1/4) (hs : h ≤ r/8) :
    ∃ g : ℝ × E → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2), ∀ y ∈ closedBall (center h p) (3*h/2),
        dil h y ∈ Ioo (0:ℝ) 1 ×ˢ ball x r ∧ g =ᶠ[𝓝 (dil h y)] f := by
  have hK : IsCompact (block h r x) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨g,hg,hc,he⟩ := LocalRoof.compact_extension (isOpen_Ioo.prod isOpen_ball)
    hK (block_subset hp hr) hd (fun _ _ => ⟨L,_,self_mem_nhdsWithin,hl⟩)
  exact ⟨g,hg,hc,fun _ hm _ hy => ⟨block_subset hp hr (sample_mem hp hh hs hm hy),
    he _ (sample_mem hp hh hs hm hy)⟩⟩

theorem kernel_sequence (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    ∃ (D : ℝ) (ρ : ℕ → ℝ) (k : ℕ → ℝ × E → ℝ),
      0 ≤ D ∧ (∀ j, Kernel μ (ρ j) D (k j)) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ j, ρ j ≤ 1/4) ∧ ∀ j, ρ j ≤ r/8 := by
  obtain ⟨B,hB,hk⟩ := kernel_scale_family μ
  let ρ := fun j : ℕ => min (min (1/4:ℝ) (r/8)) (1/((j:ℝ)+1))
  have hρ (j : ℕ) : 0 < ρ j := by unfold ρ; positivity
  choose k he using fun j => hk (ρ j) (hρ j)
  exact ⟨B,ρ,k,hB,he,squeeze_zero (fun j => (hρ j).le) (fun _ => min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat,
    fun _ => min_le_of_left_le (min_le_left _ _),fun _ => min_le_of_left_le (min_le_right _ _)⟩

end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end
