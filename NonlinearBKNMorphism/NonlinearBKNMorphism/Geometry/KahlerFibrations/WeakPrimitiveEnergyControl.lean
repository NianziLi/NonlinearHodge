import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveDistributionalLimit
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveFourCoefficients

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y]

variable {K : Set (Coord n)} {c : Patch n Y}

/-- Local domination by nonnegative integrable functions whose integrals
tend to zero. This formulation is stable under taking smaller integrands. -/
def SmallMass (K : Set (Coord n)) (f : ℝ → Coord n → ℝ) : Prop :=
  ∃ r : ℝ → Coord n → ℝ,
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ), Integrable (r ε) (chartLebesgue n) ∧
      (∀ x, 0 ≤ r ε x) ∧ ∀ x ∈ K, f ε x ≤ r ε x) ∧
    Tendsto (fun ε => ∫ x, r ε x ∂chartLebesgue n) (𝓝[≠] (0 : ℝ)) (𝓝 0)

namespace SmallMass

variable {f g : ℝ → Coord n → ℝ}

theorem of_decay (hf : ChartDecay (fun ε => K.indicator (f ε))) :
    SmallError K f := by
  apply (SmallError.of_decay hf).congr
  exact Eventually.of_forall fun ε x hx => indicator_of_mem hx _

theorem mono (hg : SmallMass K g)
    (he : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x ∈ K, f ε x ≤ g ε x) : SmallMass K f := by
  obtain ⟨r,hr,ht⟩ := hg
  refine ⟨r,?_,ht⟩
  filter_upwards [hr,he] with ε hε h
  exact ⟨hε.1,hε.2.1,fun x hx => (h x hx).trans (hε.2.2 x hx)⟩

theorem add (hf : SmallMass K f) (hg : SmallMass K g) :
    SmallMass K (fun ε x => f ε x + g ε x) := by
  obtain ⟨r,hr,ht⟩ := hf
  obtain ⟨s,hs,hu⟩ := hg
  refine ⟨fun ε x => r ε x + s ε x,?_,?_⟩
  · filter_upwards [hr,hs] with ε hε h
    exact ⟨hε.1.add h.1,fun x => add_nonneg (hε.2.1 x) (h.2.1 x),
      fun x hx => add_le_add (hε.2.2 x hx) (h.2.2 x hx)⟩
  · have h := ht.add hu
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hr,hs] with ε hε h'
    exact (integral_add hε.1 h'.1).symm

theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → Coord n → ℝ}
    (h : ∀ i, SmallMass K (F i)) : SmallMass K (fun ε x => ∑ i, F i ε x) := by
  choose r hr ht using h
  have he := eventually_all.mpr hr
  refine ⟨fun ε x => ∑ i, r i ε x,?_,?_⟩
  · filter_upwards [he] with ε hε
    exact ⟨integrable_finsetSum (f := fun i => r i ε) Finset.univ (fun i _ => (hε i).1),
      fun x => Finset.sum_nonneg (fun i _ => (hε i).2.1 x),
      fun x hx => Finset.sum_le_sum (fun i _ => (hε i).2.2 x hx)⟩
  · have h := tendsto_finsetSum (f := fun i ε => ∫ x, r i ε x ∂chartLebesgue n)
      (a := fun _ => (0 : ℝ)) Finset.univ (fun i _ => ht i)
    rw [Finset.sum_const_zero] at h
    apply h.congr'
    filter_upwards [he] with ε hε
    exact (integral_finsetSum (f := fun i => r i ε) Finset.univ (fun i _ => (hε i).1)).symm

theorem mul (hf : SmallMass K f) (hk : IsCompact K) {w : Coord n → ℝ}
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 ≤ w x) :
    SmallMass K (fun ε x => w x * f ε x) := by
  obtain ⟨r,hr,ht⟩ := hf
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hw
  refine ⟨fun ε x => |C| * r ε x,?_,?_⟩
  · filter_upwards [hr] with ε hε
    refine ⟨hε.1.const_mul _,fun _ => mul_nonneg (abs_nonneg _) (hε.2.1 _),fun x hx => ?_⟩
    have hC' := hC x hx
    rw [Real.norm_of_nonneg (hp x hx)] at hC'
    exact (mul_le_mul_of_nonneg_left (hε.2.2 x hx) (hp x hx)).trans
      (mul_le_mul_of_nonneg_right (hC'.trans (le_abs_self _)) (hε.2.1 x))
  · simp only [integral_const_mul]
    simpa only [mul_zero] using ht.const_mul |C|

theorem of_limit (hk : IsCompact K)
    (hc : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ContinuousOn (f ε) K ∧ ∀ x ∈ K, 0 ≤ f ε x)
    (ht : Tendsto (fun ε => ∫ x in K, f ε x ∂chartLebesgue n) (𝓝[≠] (0 : ℝ)) (𝓝 0)) :
    SmallMass K f := by
  refine ⟨fun ε => K.indicator (f ε),?_,?_⟩
  · filter_upwards [hc] with ε hε
    refine ⟨(hε.1.integrableOn_compact hk).integrable_indicator hk.measurableSet,
      fun x => ?_,fun x hx => (indicator_of_mem hx _).symm.le⟩
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hε.2 x hx
    · rw [indicator_of_notMem hx]
  · simp only [integral_indicator hk.measurableSet]
    exact ht

theorem tendsto (hf : SmallMass K f) (hk : IsCompact K)
    (hc : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ContinuousOn (f ε) K ∧ ∀ x ∈ K, 0 ≤ f ε x) :
    Tendsto (fun ε => ∫ x in K, f ε x ∂chartLebesgue n) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hc] with ε hε
    exact setIntegral_nonneg hk.measurableSet hε.2
  · filter_upwards [hc,hr] with ε hε h
    refine le_trans ?_ (setIntegral_le_integral (s := K) h.1 (Eventually.of_forall h.2.1))
    apply integral_mono_ae (hε.1.integrableOn_compact hk) h.1.integrableOn
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact h.2.2 x hx

end SmallMass

private theorem small_expansion {T : ℝ → Coord n → Bilinear n}
    (hk : IsCompact K) (B : Coord n → Idx n → Coord n)
    (h : ∀ i j, SmallError K (fun ε x => T ε x (B x i) (B x j)))
    (V W : Coord n → Coord n) (a b : Idx n → Coord n → ℝ)
    (ha : ∀ i, ContinuousOn (a i) K) (hb : ∀ i, ContinuousOn (b i) K)
    (hv : ∀ x ∈ K, (∑ i, a i x • B x i) = V x)
    (hw : ∀ x ∈ K, (∑ j, b j x • B x j) = W x) :
    SmallError K (fun ε x => T ε x (V x) (W x)) := by
  have h₁ (i j : Idx n) := (h i j).mul hk ((ha i).mul (hb j))
  apply (SmallError.sum (fun i => SmallError.sum (h₁ i))).congr
  refine Eventually.of_forall fun ε x hx => ?_
  rw [← hv x hx, ← hw x hx, map_sum (T ε x), sum_apply]
  simp only [map_sum, map_smul, smul_apply, smul_eq_mul, mul_assoc, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem small_varying {T : ℝ → Coord n → Bilinear n}
    (hk : IsCompact K) (h : ∀ v w, SmallError K (fun ε x => T ε x v w))
    {V W : Coord n → Coord n} (hv : ContinuousOn V K) (hw : ContinuousOn W K) :
    SmallError K (fun ε x => T ε x (V x) (W x)) :=
  small_expansion hk (fun _ => realFrame n) (fun _ _ => h _ _) V W
    (fun i x => delta i (V x)) (fun i x => delta i (W x))
    (fun i => (delta i).continuous.comp_continuousOn hv)
    (fun i => (delta i).continuous.comp_continuousOn hw)
    (fun _ _ => (realFrame n).sum_repr _) (fun _ _ => (realFrame n).sum_repr _)

private def frameComponent (A : Bilinear n) (e : Fin n → Coord n) (i : Idx n) (v : Coord n) :=
  if i.2 then -A v (e i.1) else A v (Complex.I • e i.1)

private theorem frameComponent_coeff {A : Bilinear n} {e : Fin n → Coord n}
    (hA : ∀ v, A v v = 0)
    (hJ : ∀ v w, A (Complex.I • v) (Complex.I • w) = A v w)
    (he : Adapted A e) (v : Coord n) :
    (∑ i : Idx n, frameComponent A e i v • basisVector e i) = v := by
  obtain ⟨a,b,hv⟩ := he.2.2 v
  have ha (j : Fin n) : A v (Complex.I • e j) = a j := by
    rw [hv, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hJ, he.1, he.2.1]
    simp
  have hb (j : Fin n) : A v (e j) = - b j := by
    rw [hv, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      skew_alt hA (e j), he.1, he.2.1]
    simp
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, frameComponent, basisVector, twist, ite_true, Bool.false_eq_true,
    ite_false, ha, hb, neg_neg]
  exact (Finset.sum_congr rfl (fun _ _ => add_comm _ _)).trans hv.symm

omit [T2Space Y] in
private theorem frameComponent_cont {om : Forms n Y} (ho : Kahler om) (hKd : K ⊆ d.dom)
    {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) d.dom)
    {V : Coord n → Coord n} (hv : ContinuousOn V K) (i : Idx n) :
    ContinuousOn (fun z => frameComponent (om d z) (e z) i (V z)) K := by
  have h := ((ho.1 d).1.continuousOn.mono hKd).clm_apply hv
  have h' := (he i.1).continuousOn.mono hKd
  unfold frameComponent
  by_cases hi : i.2 = true
  · simp only [hi,ite_true]
    exact (h.clm_apply h').neg
  · simp only [ite_eq_right hi]
    exact h.clm_apply (h'.const_smul Complex.I)

def projectedEnergy (e : Fin n → Coord n) (T : Bilinear n) : ℝ :=
  (projected e T none)^2 + 2 * frameMinusSq e T

theorem projectedEnergy_nonneg (e : Fin n → Coord n) (T : Bilinear n) :
    0 ≤ projectedEnergy e T := by
  unfold projectedEnergy frameMinusSq
  positivity

theorem frameNormSq_nonneg (e : Fin n → Coord n) (T : Bilinear n) :
    0 ≤ frameNormSq e T := by
  unfold frameNormSq
  positivity

private theorem basis_cont {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) K) (i : Idx n) :
    ContinuousOn (fun z => basisVector (e z) i) K := by
  unfold basisVector twist
  by_cases hi : i.2 = true
  · simp only [hi,ite_true]
    exact (he i.1).continuousOn.const_smul Complex.I
  · simp only [ite_eq_right hi]
    exact (he i.1).continuousOn

omit [T2Space Y] in
theorem projectedEnergy_small {om : Forms n Y} {u : OneForm n Y} {g : ℝ → OneForm n Y}
    (hg : StrongGraphApproximation om u g) (hc : SmoothPatch c)
    (hk : IsCompact K) (hi : K ⊆ c.dom) {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) c.dom)
    (ha : ∀ z ∈ c.dom, Adapted (om c z) (e z)) :
    SmallMass K (fun ε x => projectedEnergy (e x) (localExterior (g ε c) x)) := by
  obtain ⟨_,hα,htrc⟩ := hg.2 c hc K hk hi
  have ht := SmallMass.of_decay (htrc e (fun i => (he i).continuousOn) ha)
  have hb (i j : Idx n) :=
    small_varying (T := fun ε x => anti (localExterior (g ε c) x)) hk
      (fun v w => SmallMass.of_decay (hα v w))
      ((basis_cont he i).mono hi) ((basis_cont he j).mono hi)
  have hh (i j : Idx n) : SmallMass K (fun ε x => (anti (localExterior (g ε c) x)
      (basisVector (e x) i) (basisVector (e x) j))^2) := hb i j
  have hs := SmallMass.sum (fun i => SmallMass.sum (hh i))
  have htr : SmallMass K (fun ε x => (projected (e x) (localExterior (g ε c) x) none)^2) := ht
  apply (htr.add hs).mono
  refine Eventually.of_forall fun ε x _ => ?_
  simp only [projectedEnergy,frameMinusSq,anti_apply,← mul_assoc, mul_inv_cancel₀
    (by norm_num : (2 : ℝ) ≠ 0),one_mul,le_refl]

omit [T2Space Y] in
theorem frameNormSq_small {om : Forms n Y} (ho : Kahler om)
    (hk : IsCompact K) (hi : K ⊆ c.dom) {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) c.dom)
    (ha : ∀ z ∈ c.dom, Adapted (om c z) (e z))
    {T : ℝ → Coord n → Bilinear n}
    (hs : SmallMass K (fun ε x => frameNormSq (e x) (T ε x))) (v w : Coord n) :
    SmallError K (fun ε x => T ε x v w) := by
  have hb (i j : Idx n) : SmallError K (fun ε x =>
      T ε x (basisVector (e x) i) (basisVector (e x) j)) := by
    change SmallMass K (fun ε x => (T ε x (basisVector (e x) i) (basisVector (e x) j))^2)
    apply (hs.mul hk (continuousOn_const (c := (2 : ℝ))) (fun _ _ => by norm_num)).mono
    refine Eventually.of_forall fun ε x _ => ?_
    simp only [frameNormSq,← mul_assoc,mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_mul]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
      ∑ l, (T ε x (basisVector (e x) k) (basisVector (e x) l))^2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun l =>
      (T ε x (basisVector (e x) i) (basisVector (e x) l))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h (x) (hx : x ∈ K) := (ho.1 c).2.2 x (hi hx)
  exact small_expansion hk (fun x => basisVector (e x)) hb (fun _ => v) (fun _ => w)
    _ _ (frameComponent_cont ho hi he (continuousOn_const (c := v)))
    (frameComponent_cont ho hi he (continuousOn_const (c := w)))
    (fun x hx => frameComponent_coeff (h x hx).1 (h x hx).2.1 (ha x (hi hx)) v)
    (fun x hx => frameComponent_coeff (h x hx).1 (h x hx).2.1 (ha x (hi hx)) w)

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
