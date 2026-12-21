import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveAtlasApproximation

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

/-- A square error bounded on a set by integrable majorants with vanishing
total mass. Using a majorant avoids assuming separate measurability of every
component after changing coordinates. -/
def SmallError (K : Set (Coord n)) (f : ℝ → Coord n → ℝ) : Prop :=
  ∃ g : ℝ → Coord n → ℝ,
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ), Integrable (g ε) (chartLebesgue n) ∧
      (∀ x, 0 ≤ g ε x) ∧ ∀ x ∈ K, f ε x ^ 2 ≤ g ε x) ∧
    Tendsto (fun ε => ∫ x, g ε x ∂chartLebesgue n) (𝓝[≠] (0 : ℝ)) (𝓝 0)

namespace SmallError

variable {K L : Set (Coord n)} {f g : ℝ → Coord n → ℝ}

theorem of_decay (h : ChartDecay f) : SmallError K f :=
  ⟨fun ε x => f ε x^2, h.1.mono fun _ hi => ⟨hi,fun _ => sq_nonneg _,fun _ _ => le_rfl⟩,h.2⟩

theorem zero : SmallError K (fun _ _ => 0) := by
  apply of_decay
  simp [ChartDecay]

theorem congr (h : SmallError K f)
    (he : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x ∈ K, f ε x = g ε x) : SmallError K g := by
  obtain ⟨r,hr,ht⟩ := h
  refine ⟨r,?_,ht⟩
  filter_upwards [hr,he] with ε hε he'
  exact ⟨hε.1,hε.2.1,fun x hx => by rw [← he' x hx]; exact hε.2.2 x hx⟩

theorem neg (h : SmallError K f) : SmallError K (fun ε x => - f ε x) := by
  obtain ⟨r,hr,ht⟩ := h
  refine ⟨r,?_,ht⟩
  filter_upwards [hr] with ε hε
  exact ⟨hε.1,hε.2.1,fun x hx => by simpa using hε.2.2 x hx⟩

theorem mul (h : SmallError K f) (hk : IsCompact K) {w : Coord n → ℝ}
    (hw : ContinuousOn w K) : SmallError K (fun ε x => w x * f ε x) := by
  obtain ⟨r,hr,ht⟩ := h
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hw.pow 2)
  refine ⟨fun ε x => |C| * r ε x,?_,?_⟩
  · filter_upwards [hr] with ε hε
    refine ⟨hε.1.const_mul _,fun _ => mul_nonneg (abs_nonneg _) (hε.2.1 _),fun x hx => ?_⟩
    rw [mul_pow]
    have hm := hC x hx
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] at hm
    exact mul_le_mul (hm.trans (le_abs_self _)) (hε.2.2 x hx) (sq_nonneg _) (abs_nonneg _)
  · simp only [integral_const_mul]
    simpa only [mul_zero] using ht.const_mul |C|

theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → Coord n → ℝ}
    (h : ∀ i, SmallError K (F i)) : SmallError K (fun ε x => ∑ i, F i ε x) := by
  choose r hr ht using h
  let c := (Fintype.card ι : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i, Integrable (r i ε) (chartLebesgue n) ∧
      (∀ x, 0 ≤ r i ε x) ∧ ∀ x ∈ K, F i ε x^2 ≤ r i ε x :=
    eventually_all.mpr hr
  refine ⟨fun ε x => c * ∑ i, r i ε x,?_,?_⟩
  · filter_upwards [hev] with ε hε
    refine ⟨(integrable_finsetSum (f := fun i => r i ε) Finset.univ
      (fun i _ => (hε i).1)).const_mul _,
      fun x => mul_nonneg hc (Finset.sum_nonneg (fun i _ => (hε i).2.1 x)),fun x hx => ?_⟩
    have hb : (∑ i, F i ε x)^2 ≤ c * ∑ i, F i ε x^2 := by
      simpa [c] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : ι => (1 : ℝ)) (fun i => F i ε x)
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => (hε i).2.2 x hx)) hc)
  · have h := tendsto_finsetSum (f := fun i ε => ∫ x, r i ε x ∂chartLebesgue n)
      (a := fun _ => (0 : ℝ)) Finset.univ (fun i _ => ht i)
    have h' := h.const_mul c
    rw [Finset.sum_const_zero,mul_zero] at h'
    apply h'.congr'
    filter_upwards [hev] with ε hε
    rw [integral_const_mul, integral_finsetSum (f := fun i => r i ε) Finset.univ
      (fun i _ => (hε i).1)]

theorem decay (h : SmallError K f) (hk : MeasurableSet K)
    (hm : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (f ε) ((chartLebesgue n).restrict K)) :
    ChartDecay (fun ε => K.indicator (f ε)) := by
  obtain ⟨r,hr,ht⟩ := h
  have hb : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      Integrable (fun x => (K.indicator (f ε) x)^2) (chartLebesgue n) ∧
      (∫ x, (K.indicator (f ε) x)^2 ∂chartLebesgue n) ≤ ∫ x, r ε x ∂chartLebesgue n := by
    filter_upwards [hr,hm] with ε hε hh
    have hx : ∀ x, (K.indicator (f ε) x)^2 ≤ r ε x := by
      intro x
      by_cases hi : x ∈ K
      · rw [indicator_of_mem hi]
        exact hε.2.2 x hi
      · simpa [indicator_of_notMem hi] using hε.2.1 x
    have hme : AEStronglyMeasurable (K.indicator (f ε)) (chartLebesgue n) :=
      (aestronglyMeasurable_indicator_iff hk).mpr hh
    have hi : Integrable (fun x => (K.indicator (f ε) x)^2) (chartLebesgue n) := by
      apply hε.1.mono' (hme.pow 2)
      filter_upwards with x
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact hx x
    exact ⟨hi,integral_mono hi hε.1 hx⟩
  exact ⟨hb.mono fun _ h => h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (hb.mono fun _ h => h.2)⟩

end SmallError

/-- Transport small square errors by an injective coordinate map defined near a
compact set. The upper bound uses the determinant of the map from the source
of the error to the target, so no separate lower bound is needed. -/
theorem SmallError.change {K L : Set (Coord n)} {f F : ℝ → Coord n → ℝ}
    (h : SmallError K f) (hk : IsCompact K) {g : Coord n → Coord n}
    (hg : ∀ y ∈ K, ContDiffAt ℝ ∞ g y) (hi : InjOn g K)
    (he : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (∀ y ∈ K, F ε (g y) = f ε y) ∧
      ∀ x ∈ L, x ∉ g '' K → F ε x = 0) :
    SmallError L F := by
  classical
  obtain ⟨r,hr,ht⟩ := h
  let inv := Function.invFunOn g K
  have hv : LeftInvOn inv g K := hi.leftInvOn_invFunOn
  let S := g '' K
  let w := fun y => |(fderiv ℝ g y).det|
  let t := fun ε => S.indicator (r ε ∘ inv)
  have hd (y) (hy : y ∈ K) : HasFDerivWithinAt g (fderiv ℝ g y) K y :=
    ((hg y hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hw : ContinuousOn w K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn (show ContinuousOn (fderiv ℝ g) K
      from fun y hy => ((hg y hy).continuousAt_fderiv (by simp)).continuousWithinAt)).abs
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hw
  have hh : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Integrable (t ε) (chartLebesgue n) ∧
      (∀ x, 0 ≤ t ε x) ∧ (∀ x ∈ L, F ε x ^ 2 ≤ t ε x) ∧
      (∫ x, t ε x ∂chartLebesgue n) ≤ |C| * ∫ y, r ε y ∂chartLebesgue n := by
    filter_upwards [hr,he] with ε hε he'
    have hm (y) (hy : y ∈ K) : t ε (g y) = r ε y := by
      simp only [t, indicator_of_mem (show g y ∈ S from mem_image_of_mem g hy),
        Function.comp_apply, hv hy]
    have ho (x) (hx : x ∉ S) : t ε x = 0 := indicator_of_notMem hx _
    have hwr : IntegrableOn (fun y => w y * r ε y) K (chartLebesgue n) :=
      IntegrableOn.continuousOn_mul hw hε.1.integrableOn hk
    have heq : EqOn (fun y => |(fderiv ℝ g y).det| • t ε (g y)) (fun y => w y * r ε y) K := by
      intro y hy
      dsimp only
      rw [hm y hy]
      rfl
    constructor
    · have hs : Function.support (t ε) ⊆ S :=
        fun x hx => Classical.byContradiction fun h => hx (ho x h)
      apply (integrableOn_iff_integrable_of_support_subset hs).mp
      apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        (chartLebesgue n) hk.measurableSet hd hi (t ε)).mpr
      exact (integrableOn_congr_fun heq hk.measurableSet).mpr hwr
    refine ⟨?_,?_,?_⟩
    · intro x
      by_cases hx : x ∈ S
      · obtain ⟨y,hy,rfl⟩ := hx
        rw [hm y hy]
        exact hε.2.1 y
      · rw [ho x hx]
    · intro x hx
      by_cases hs : x ∈ S
      · obtain ⟨y,hy,rfl⟩ := hs
        rw [hm y hy,he'.1 y hy]
        exact hε.2.2 y hy
      · rw [ho x hs, he'.2 x hx hs]
        simp
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho,
        integral_image_eq_integral_abs_det_fderiv_smul (chartLebesgue n) hk.measurableSet hd hi,
        setIntegral_congr_fun hk.measurableSet heq]
      have hb : (∫ y in K, w y * r ε y ∂chartLebesgue n) ≤
          ∫ y in K, |C| * r ε y ∂chartLebesgue n := by
        apply integral_mono_ae hwr (hε.1.integrableOn.const_mul _)
        filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
        apply mul_le_mul_of_nonneg_right _ (hε.2.1 y)
        exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hC y hy).trans (le_abs_self _))
      rw [integral_const_mul] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hε.1
        (Eventually.of_forall hε.2.1)) (abs_nonneg _))
  refine ⟨t, hh.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩),?_⟩
  have hu := ht.const_mul |C|
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hh.mono fun _ h => integral_nonneg h.2.1) (hh.mono fun _ h => h.2.2.2)

def compactOverlap (c d : Patch n Y) (L K : Set (Coord n)) :=
  K ∩ d.param ⁻¹' (c.param '' L)

variable {c d : Patch n Y} {L K : Set (Coord n)}

theorem compactOverlap_compact (hL : IsCompact L) (hLc : L ⊆ c.dom)
    (hK : IsCompact K) (hKd : K ⊆ d.dom) : IsCompact (compactOverlap c d L K) := by
  have him : IsCompact (c.param '' L) :=
    hL.image_of_continuousOn (fun x hx => (c.hol x (hLc hx)).continuousAt.continuousWithinAt)
  refine hK.of_isClosed_subset (isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)) inter_subset_left
  intro y hy
  by_cases hk : y ∈ K
  · have hn : d.param y ∉ c.param '' L := fun h => hy ⟨hk,h⟩
    filter_upwards [(d.hol y (hKd hk)).continuousAt (him.isClosed.isOpen_compl.mem_nhds hn)]
      with z hz
    exact fun h => hz h.2
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hk] with z hz
    exact fun h => hz h.1

omit [T2Space Y] in
theorem overlap_transition (hc : SmoothPatch c) (hd : SmoothPatch d)
    {x : Coord n} (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) :
    ContDiffAt ℂ ∞ (changeParam c d) x := by
  have h : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ (changeParam c d) x :=
    (hd.2.contMDiffAt (d.openImage.mem_nhds hi)).comp x
      (hc.1.contMDiffAt (c.openDom.mem_nhds hx))
  exact contMDiffAt_iff_contDiffAt.mp h

omit [T2Space Y] in
theorem compactOverlap_data (hLc : L ⊆ c.dom) (hKd : K ⊆ d.dom)
    {y : Coord n} (hy : y ∈ compactOverlap c d L K) :
    d.param y ∈ chartSet c ∧ changeParam d c y ∈ L ∧
    c.param (changeParam d c y) = d.param y ∧
    c.param (changeParam d c y) ∈ chartSet d ∧
    changeParam c d (changeParam d c y) = y := by
  obtain ⟨hk,x,hx,he⟩ := hy
  have hv : d.param y ∈ chartSet c := ⟨x,hLc hx,he⟩
  have hz : c.param (changeParam d c y) = d.param y := (readSpec c hv).2.1
  have ht : changeParam d c y = x := by
    change reader c (d.param y) = _
    rw [← he]
    exact (Classical.choose_spec (patchInverse c)).1 _ (hLc hx)
  refine ⟨hv,ht.symm ▸ hx,hz,⟨y,hKd hk,hz.symm⟩,?_⟩
  change reader d (c.param (changeParam d c y)) = _
  rw [hz]
  exact (Classical.choose_spec (patchInverse d)).1 _ (hKd hk)

/-- Restrict a pulled back error to a fixed compact subset of an arbitrary
target chart. The source and target subsets need not cover the full overlap. -/
theorem small_on_target (hc : SmoothPatch c) (hd : SmoothPatch d)
    (hL : IsCompact L) (hLc : L ⊆ c.dom) (hK : IsCompact K) (hKd : K ⊆ d.dom)
    {f : ℝ → Coord n → ℝ}
    (hf : SmallError (compactOverlap c d L K) (fun ε y => f ε (changeParam d c y)))
    (hs : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x ∈ L,
      (c.param x ∈ chartSet d → changeParam c d x ∉ K) → f ε x = 0) :
    SmallError L f := by
  have hg (y) (hy : y ∈ compactOverlap c d L K) :
      ContDiffAt ℝ ∞ (changeParam d c) y :=
    (overlap_transition hd hc (hKd hy.1) (compactOverlap_data hLc hKd hy).1).restrict_scalars ℝ
  have hi : InjOn (changeParam d c) (compactOverlap c d L K) :=
    (show LeftInvOn (changeParam c d) (changeParam d c) (compactOverlap c d L K) from
      fun _ hy => (compactOverlap_data hLc hKd hy).2.2.2.2).injOn
  refine hf.change (compactOverlap_compact hL hLc hK hKd) hg hi ?_
  filter_upwards [hs] with ε hε
  refine ⟨fun _ _ => rfl, fun x hx hn => hε x hx ?_⟩
  intro hd' hk
  have he : d.param (changeParam c d x) = c.param x := (readSpec d hd').2.1
  apply hn
  refine ⟨changeParam c d x, ⟨hk,x,hx,he.symm⟩,?_⟩
  change reader c (d.param (changeParam c d x)) = _
  rw [he]
  exact (Classical.choose_spec (patchInverse c)).1 _ (hLc hx)

def movedDirection (c d : Patch n Y) (v : Coord n) (y : Coord n) :=
  fderiv ℝ (changeParam c d) (changeParam d c y) v

omit [T2Space Y] in
theorem movedDirection_cont (hc : SmoothPatch c) (hd : SmoothPatch d)
    (hLc : L ⊆ c.dom) (hKd : K ⊆ d.dom) (v : Coord n) :
    ContinuousOn (movedDirection c d v) (compactOverlap c d L K) := by
  intro y hy
  obtain ⟨h₁,h₂,_,h₄,_⟩ := compactOverlap_data hLc hKd hy
  have ht := (overlap_transition hc hd (hLc h₂) h₄).restrict_scalars ℝ
  exact (((ht.continuousAt_fderiv (by simp)).comp
    (overlap_transition hd hc (hKd hy.1) h₁).continuousAt).clm_apply
      continuousAt_const).continuousWithinAt

omit [T2Space Y] in
theorem small_covector (hK : IsCompact K) {f : ℝ → Coord n → Covector n}
    (hf : ∀ v, ChartDecay (fun ε x => f ε x v))
    {V : Coord n → Coord n} (hv : ContinuousOn V K) :
    SmallError K (fun ε x => f ε x (V x)) := by
  have hi (i : Idx n) :=
    (SmallError.of_decay (hf (realFrame n i))).mul hK
      ((delta i).continuous.comp_continuousOn hv)
  apply (SmallError.sum hi).congr
  refine Eventually.of_forall fun ε x _ => ?_
  have he : ∑ i, delta i (V x) • realFrame n i = V x := (realFrame n).sum_repr _
  have ha := congrArg (f ε x) he
  simpa only [map_sum,map_smul,smul_eq_mul,Function.comp_apply] using ha

theorem onOverlapOne_decay (hc : SmoothPatch c) (hd : SmoothPatch d)
    (hL : IsCompact L) (hLc : L ⊆ c.dom) (hK : IsCompact K) (hKd : K ⊆ d.dom)
    {f : ℝ → Coord n → Covector n} (hf : ∀ v, ChartDecay (fun ε x => f ε x v))
    (hs : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ y ∉ K, f ε y = 0) (v : Coord n) :
    SmallError L (fun ε x => onOverlap₁ c d (f ε) x v) := by
  apply small_on_target hc hd hL hLc hK hKd
  · apply (small_covector (compactOverlap_compact hL hLc hK hKd) hf
      (movedDirection_cont hc hd hLc hKd v)).congr
    refine Eventually.of_forall fun ε y hy => ?_
    obtain ⟨_,_,_,hi,he⟩ := compactOverlap_data hLc hKd hy
    simp only [onOverlap₁,ite_eq_left hi,he,movedDirection]
  · filter_upwards [hs] with ε hε x _ hx
    unfold onOverlap₁
    split
    next h => rw [hε _ (hx h)]; rfl
    next => rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
