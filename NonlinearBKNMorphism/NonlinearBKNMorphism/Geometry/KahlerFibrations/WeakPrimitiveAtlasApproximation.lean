import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveChartRows
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FiniteKahlerAtlasPartition

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

open scoped Manifold

abbrev Covector (n : ℕ) := Coord n →L[ℝ] ℝ

/-- Exterior derivative in a real coordinate frame. -/
def altJet (M : Bilinear n) : Bilinear n := M - M.flip

/-- The local exterior derivative of a smooth one-form. -/
def localExterior (b : Coord n → Covector n) (z : Coord n) : Bilinear n :=
  altJet (fderiv ℝ b z)

/-- The zeroth-order commutator of d with a smooth localization. -/
def cutExterior (χ : Coord n → ℝ) (a : Coord n → Covector n) (z : Coord n) :
    Bilinear n :=
  altJet ((fderiv ℝ χ z).smulRight (a z))

theorem altJet_apply (M : Bilinear n) (v w : Coord n) :
    altJet M v w = M v w - M w v := rfl

private lemma decay_congr {A B : ℝ → Coord n → ℝ} (h : ChartDecay A)
    (he : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), A ε =ᵐ[chartLebesgue n] B ε) : ChartDecay B := by
  constructor
  · filter_upwards [h.1,he] with ε hi ha
    apply hi.congr
    filter_upwards [ha] with x hx
    rw [hx]
  · apply h.2.congr'
    filter_upwards [he] with ε hh
    apply integral_congr_ae
    filter_upwards [hh] with x hx
    rw [hx]

private lemma eval_L2 {a : Coord n → Covector n}
    (hu : Measurable a) (hu2 : MemLp a 2 (chartLebesgue n)) (v : Coord n) :
    Measurable (fun x => a x v) ∧ MemLp (fun x => a x v) 2 (chartLebesgue n) := by
  have hm : Measurable (fun x => a x v) :=
    (show Continuous (fun l : Covector n => l v) from
      continuous_id.clm_apply continuous_const).measurable.comp hu
  refine ⟨hm, (hu2.norm.const_mul ‖v‖).mono hm.aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  exact (a x).le_opNorm v

private lemma mul_L2 {u f : Coord n → ℝ} (hu : MemLp u 2 (chartLebesgue n))
    (hf : Continuous f) (hc : HasCompactSupport f) : MemLp (f * u) 2 (chartLebesgue n) :=
  (hf.memLp_of_hasCompactSupport (p := ⊤) hc).mul hu

def smoothCovector (ρ χ : Coord n → ℝ) (a : Coord n → Covector n) (ε : ℝ)
    (x : Coord n) : Covector n :=
  ∑ i : Idx n, moll ρ (χ * (fun z => a z (realFrame n i))) ε x • delta i

private lemma smoothCovector_eval {ρ χ : Coord n → ℝ} {a : Coord n → Covector n}
    (hu : Measurable a) (hu2 : MemLp a 2 (chartLebesgue n))
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) {ε : ℝ} (hε : ε ≠ 0)
    (v : Coord n) :
    (fun x => smoothCovector ρ χ a ε x v) = moll ρ (χ * (fun z => a z v)) ε := by
  funext x
  have hi (i : Idx n) := moll_integrable
    (hχ.measurable.mul (eval_L2 hu hu2 (realFrame n i)).1)
    (mul_L2 (eval_L2 hu hu2 _).2 hχ hcχ) hρ hc hε x
  simp only [smoothCovector, sum_apply, smul_apply,
    smul_eq_mul, moll]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ (fun i _ => (hi i).mul_const (delta i v))]
  apply integral_congr_ae
  filter_upwards with z
  have he : ∑ i, delta i v • realFrame n i = v := (realFrame n).sum_repr v
  have hav := congrArg (a (x - ε • z)) he
  simp only [map_sum, map_smul, smul_eq_mul] at hav
  simp only [Pi.mul_apply, ← hav, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma smoothCovector_smooth {ρ χ : Coord n → ℝ} {a : Coord n → Covector n}
    (hu : Measurable a) (hu2 : MemLp a 2 (chartLebesgue n))
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ∞ (smoothCovector ρ χ a ε) := by
  refine ContDiff.sum (f := fun i x =>
    moll ρ (χ * (fun z => a z (realFrame n i))) ε x • delta i) (fun i _ => ?_)
  exact (moll_smooth_deriv (hχ.measurable.mul (eval_L2 hu hu2 _).1)
    (mul_L2 (eval_L2 hu hu2 _).2 hχ hcχ) hρ hc hε).1.smul contDiff_const

private lemma smoothCovector_support {ρ χ : Coord n → ℝ} (a : Coord n → Covector n)
    {O : Set (Coord n)} (ho : IsOpen O) (hcχ : HasCompactSupport χ) (hiχ : tsupport χ ⊆ O)
    (hc : HasCompactSupport ρ) :
    ∀ᶠ ε : ℝ in 𝓝 0, HasCompactSupport (smoothCovector ρ χ a ε) ∧
      tsupport (smoothCovector ρ χ a ε) ⊆ O := by
  let w := fun ε (i : Idx n) => moll ρ (χ * (fun z => a z (realFrame n i))) ε
  have he : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, HasCompactSupport (w ε i) ∧ tsupport (w ε i) ⊆ O :=
    eventually_all.mpr fun _ =>
      moll_support_chart _ _ ho hcχ.mul_right (tsupport_mul_subset_left.trans hiχ) hc
  filter_upwards [he] with ε hε
  have hk := isCompact_iUnion (fun i => (hε i).1.isCompact)
  have hs : tsupport (smoothCovector ρ χ a ε) ⊆ ⋃ i, tsupport (w ε i) := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_contra hn
    apply hx
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnx : x ∉ tsupport (w ε i) := fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
    exact (congrArg (· • delta i) (image_eq_zero_of_notMem_tsupport hnx)).trans (zero_smul _ _)
  exact ⟨hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans (iUnion_subset fun i => (hε i).2)⟩

private lemma smooth_eval_deriv {b : Coord n → Covector n} (hb : ContDiff ℝ ∞ b)
    (x v w : Coord n) :
    fderiv ℝ (fun y => b y w) x v = fderiv ℝ b x v w := by
  have h := ((hb.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))).fderiv
  simp only [h, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

private lemma patch_representative {χ : Coord n → ℝ} {u : Coord n → Covector n}
    (hu : MemLp u 2 ((chartLebesgue n).restrict (tsupport χ))) :
    ∃ a : Coord n → Covector n, Measurable a ∧ MemLp a 2 (chartLebesgue n) ∧
      a =ᵐ[chartLebesgue n] (tsupport χ).indicator u := by
  have h : MemLp ((tsupport χ).indicator u) 2 (chartLebesgue n) :=
    (memLp_indicator_iff_restrict (isClosed_tsupport _).measurableSet.nullMeasurableSet).mpr hu
  exact ⟨h.toLp _, (Lp.stronglyMeasurable (h.toLp _)).measurable, Lp.memLp _, h.coeFn_toLp⟩

private def symbolRow (B : Terms n → Coord n → ℝ) (χ : Coord n → ℝ)
    (a : Coord n → Covector n) (x : Coord n) : ℝ :=
  ∑ k, (B k x * fderiv ℝ χ x (direction k)) * a x (axis (component k))

private lemma symbolRow_L2 {χ : Coord n → ℝ} {a : Coord n → Covector n}
    (hu : Measurable a) (hu2 : MemLp a 2 (chartLebesgue n))
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    {B : Terms n → Coord n → ℝ} (hB : ∀ k, BoundedCoefficient (B k)) :
    Measurable (symbolRow B χ a) ∧ MemLp (symbolRow B χ a) 2 (chartLebesgue n) := by
  have hc (k : Terms n) : Continuous (fun x => B k x * fderiv ℝ χ x (direction k)) :=
    (hB k).diff.continuous.mul ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
  constructor
  · exact Finset.measurable_sum _ fun k _ => (hc k).measurable.mul (eval_L2 hu hu2 _).1
  · apply memLp_finsetSum
    intro k _
    have ht : HasCompactSupport (fun x => fderiv ℝ χ x (direction k)) :=
      (hcχ.fderiv ℝ).comp_left (g := fun L : Covector n => L (direction k)) (by simp)
    exact mul_L2 (eval_L2 hu hu2 _).2 (hc k) (HasCompactSupport.mul_left (f := B k) ht)

private lemma patch_equation {u : OneForm n Y} {c : Patch n Y} {χ : Coord n → ℝ}
    {a : Coord n → Covector n} (hu : Measurable a) (hu2 : MemLp a 2 (chartLebesgue n))
    (ha : a =ᵐ[chartLebesgue n] (tsupport χ).indicator (u c)) (hχ : Test c χ)
    {B F : Terms n → Coord n → ℝ} (hF : ∀ k, BoundedCoefficient (F k))
    (he : ∀ k x, x ∈ tsupport χ → F k x = B k x)
    (hz : ∀ φ, Test c φ → (∑ k, weakTerm (fun z => u c z (axis (component k)))
        (B k) (direction k) φ) = 0) :
    ChartEquation (fun k => χ * (fun z => a z (axis (component k)))) F direction
      (symbolRow F χ a) := by
  intro ψ hs hc
  let g := fun (k : Terms n) x => ψ x * ((F k x * fderiv ℝ χ x (direction k)) *
    a x (axis (component k)))
  have hg (k : Terms n) : Integrable (g k) (chartLebesgue n) :=
    cutoff_integrable _ (eval_L2 hu hu2 _).2 (hF k).diff.continuous hχ.1 hs.continuous hc
  have hw (k : Terms n) : weakTerm (χ * fun z => a z (axis (component k))) (F k)
      (direction k) ψ =
      weakTerm (fun z => u c z (axis (component k))) (B k) (direction k) (χ * ψ) +
      ∫ x, g k x ∂chartLebesgue n := by
    rw [weakTerm_cutoff _ (eval_L2 hu hu2 _).2 (hF k) hχ.1 hs hc]
    apply congrArg (· + ∫ x, g k x ∂chartLebesgue n)
    rw [← weakTerm_localize _ (he k)]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    by_cases hx' : x ∈ tsupport χ
    · rw [hx, indicator_of_mem hx', indicator_of_mem hx']
    · rw [hx, indicator_of_notMem hx', indicator_of_notMem hx']
      rfl
  have hz' := hz (χ * ψ) ⟨hχ.1.mul hs, hc.mul_left, tsupport_mul_subset_left.trans hχ.2.2⟩
  simp only [hw, Finset.sum_add_distrib, hz', zero_add]
  rw [← integral_finsetSum (f := g) Finset.univ (fun k _ => hg k)]
  apply integral_congr_ae
  filter_upwards with x
  exact (Finset.mul_sum _ _ _).symm

private lemma projected_zero (e : Fin n → Coord n) (r : Option (PairIndex n)) :
    projected e 0 r = 0 := by
  cases r with
  | none => simp [projected]
  | some j =>
    simp only [projected]
    cases slots j <;> simp

private lemma symbolRow_projected {om : Forms n Y} {c : Patch n Y} (ho : Kahler om)
    {e : Coord n → Fin n → Coord n} (he : ∀ x ∈ c.dom, Adapted (om c x) (e x))
    {u : OneForm n Y} {χ : Coord n → ℝ} {a : Coord n → Covector n}
    (ha : a =ᵐ[chartLebesgue n] (tsupport χ).indicator (u c)) (hχ : Test c χ)
    {r : Option (PairIndex n)} {F : Terms n → Coord n → ℝ}
    (hF : ∀ k x, x ∈ tsupport χ → F k x = frameRow om c e r k x) :
    symbolRow F χ a =ᵐ[chartLebesgue n] fun x => projected (e x) (cutExterior χ (u c) x) r := by
  filter_upwards [ha] with x hx
  by_cases h : x ∈ tsupport χ
  · have hx' : a x = u c x := hx.trans (indicator_of_mem h _)
    have hd := hχ.2.2 h
    refine Eq.trans ?_ (projected_row ho c hd e (he _ hd)
      ((fderiv ℝ χ x).smulRight (u c x)) _ (altJet_apply _) r)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF k x h,hx',mul_assoc]
    rfl
  · have hd : x ∉ tsupport (fderiv ℝ χ) := fun hh => h (tsupport_fderiv_subset ℝ hh)
    have hz : cutExterior χ (u c) x = 0 := by
      ext v w
      simp [cutExterior, altJet_apply, image_eq_zero_of_notMem_tsupport hd]
    simp [symbolRow, hz, image_eq_zero_of_notMem_tsupport hd, projected_zero]

private lemma moll_projected {om : Forms n Y} {c : Patch n Y} (ho : Kahler om)
    {e : Coord n → Fin n → Coord n} (he : ∀ x ∈ c.dom, Adapted (om c x) (e x))
    {a : Coord n → Covector n} (hu : Measurable a) (hu2 : MemLp a 2 (chartLebesgue n))
    {χ ρ : Coord n → ℝ} (hχ : Test c χ)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {O : Set (Coord n)} (hi : O ⊆ c.dom)
    {r : Option (PairIndex n)} {F : Terms n → Coord n → ℝ}
    (hF : ∀ k x, x ∈ O → F k x = frameRow om c e r k x)
    {ε : ℝ} (hε : ε ≠ 0) (hs : tsupport (smoothCovector ρ χ a ε) ⊆ O)
    (x : Coord n) :
    (∑ k : Terms n, F k x * fderiv ℝ (moll ρ
       (χ * (fun z => a z (axis (component k)))) ε) x (direction k)) =
    projected (e x) (localExterior (smoothCovector ρ χ a ε) x) r := by
  let b := smoothCovector ρ χ a ε
  have hb : ContDiff ℝ ∞ b := smoothCovector_smooth hu hu2 hχ.1.continuous hχ.2.1 hρ hc hε
  have hd (k : Terms n) : fderiv ℝ (moll ρ
      (χ * (fun z => a z (axis (component k)))) ε) x (direction k) =
      fderiv ℝ b x (direction k) (axis (component k)) := by
    rw [← smoothCovector_eval hu hu2 hχ.1.continuous hχ.2.1 hρ.continuous hc hε]
    exact smooth_eval_deriv hb _ _ _
  simp_rw [hd]
  by_cases hx : x ∈ O
  · refine Eq.trans ?_ (projected_row ho c (hi hx) e (he x (hi hx)) (fderiv ℝ b x)
      _ (altJet_apply _) r)
    exact Finset.sum_congr rfl fun k _ => by rw [hF k x hx]; rfl
  · have hn : x ∉ tsupport (fderiv ℝ b) := fun h => hx (hs (tsupport_fderiv_subset ℝ h))
    have hz : localExterior b x = 0 := by
      ext v w
      simp [localExterior,altJet_apply,image_eq_zero_of_notMem_tsupport hn]
    change _ = projected (e x) (localExterior b x) r
    simp [hz,projected_zero,image_eq_zero_of_notMem_tsupport hn]

/-- In one holomorphic chart, the same smooth compactly supported one-forms
approximate the localized input and its projected exterior derivative. The
ambient functions are extended by zero outside a *fixed* compact subset. -/
def PatchApproximation (om : Forms n Y) (u : OneForm n Y) (c : Patch n Y)
    (χ : Coord n → ℝ) (e : Coord n → Fin n → Coord n)
    (K : Set (Coord n)) (b : ℝ → Coord n → Covector n) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (fun z => e z i) c.dom) ∧
  (∀ z ∈ c.dom, Adapted (om c z) (e z)) ∧
  IsCompact K ∧ K ⊆ c.dom ∧ tsupport χ ⊆ K ∧
  (∀ᶠ ε : ℝ in 𝓝[≠] 0, ContDiff ℝ ∞ (b ε) ∧ tsupport (b ε) ⊆ K) ∧
  (∀ v : Coord n, ChartDecay (fun ε x => b ε x v - χ x * u c x v)) ∧
  (∀ r, ChartDecay (fun ε x => projected (e x) (localExterior (b ε) x) r -
    projected (e x) (cutExterior χ (u c) x) r))

/-- The only integrability needed here is local L² on the support of χ.
The input need not be pointwise measurable or differentiable. -/
theorem patchApproximation {om : Forms n Y} (ho : Kahler om)
    {u : OneForm n Y} (ht : Primitive om u) (ha : TypeOneOne u)
    {c : Patch n Y} {χ : Coord n → ℝ} (hχ : Test c χ)
    (hu : MemLp (u c) 2 ((chartLebesgue n).restrict (tsupport χ))) :
    ∃ e K b, PatchApproximation om u c χ e K b := by
  obtain ⟨e,he,hA,hB,-,hz⟩ := chartRows ho c
  obtain ⟨a,ham,ha2,hae⟩ := patch_representative hu
  obtain ⟨O,η,hO,hχO,hη,hk,hi,hd⟩ :=
    local_cutoff c.openDom hχ.2.1.isCompact hχ.2.2
  have hOη : O ⊆ tsupport η := fun x hx => subset_closure
    (show x ∈ Function.support η by rw [Function.mem_support, hη x hx]; exact one_ne_zero)
  let bump : ContDiffBump (0 : Coord n) := ⟨1, 2, by norm_num, by norm_num⟩
  let ρ := bump.normed (chartLebesgue n)
  have hρ : ContDiff ℝ ∞ ρ := bump.contDiff_normed
  have hc : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hp : ∀ z, 0 ≤ ρ z := bump.nonneg_normed
  have hm : (∫ z, ρ z ∂chartLebesgue n) = 1 := bump.integral_normed
  let b := smoothCovector ρ χ a
  have hs : ∀ᶠ ε : ℝ in 𝓝[≠] 0, tsupport (b ε) ⊆ O :=
    ((smoothCovector_support a hO hχ.2.1 hχO hc).mono fun _ h => h.2).filter_mono
      nhdsWithin_le_nhds
  refine ⟨e,tsupport η,b,he,hA,hk.isCompact,hi,hχO.trans hOη,?_,?_,?_⟩
  · filter_upwards [hs, self_mem_nhdsWithin] with ε hs' hε
    exact ⟨smoothCovector_smooth ham ha2 hχ.1.continuous hχ.2.1 hρ hc hε,hs'.trans hOη⟩
  · intro v
    have h := eval_L2 ham ha2 v
    apply decay_congr (moll_convergence (hχ.1.continuous.measurable.mul h.1)
      (mul_L2 h.2 hχ.1.continuous hχ.2.1) hρ hc hp hm)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hh := smoothCovector_eval ham ha2 hχ.1.continuous hχ.2.1 hρ.continuous hc
      (show ε ≠ 0 from hε) v
    rw [← hh]
    filter_upwards [hae] with x hx
    by_cases hx' : x ∈ tsupport χ
    · simp only [hx, indicator_of_mem hx', Pi.mul_apply, b]
    · simp [b, image_eq_zero_of_notMem_tsupport hx']
  · intro r
    let F := fun k => η * frameRow om c e r k
    have hF (k) : BoundedCoefficient (F k) :=
      (local_extension c.openDom hd hk hi
        (ChartCoefficientOn.of_contDiffOn c.openDom ((hB r k).of_le (by simp)))).1
    have heq (k) (x) (hx : x ∈ O) : F k x = frameRow om c e r k x := by
      simp only [F, Pi.mul_apply, hη x hx, one_mul]
    have he' := fun k x hx => heq k x (hχO hx)
    have hL := symbolRow_L2 ham ha2 hχ.1 hχ.2.1 hF
    have hEq := patch_equation (u := u) ham ha2 hae hχ hF he' (hz u ht ha r)
    have hG := friedrichsChartSystem _ F direction _ ρ
      (fun k => hχ.1.continuous.measurable.mul (eval_L2 ham ha2 _).1)
      (fun k => mul_L2 (eval_L2 ham ha2 _).2 hχ.1.continuous hχ.2.1)
      hL.1 hL.2 hF hρ hc hp hm hEq
    apply decay_congr hG.2.2
    filter_upwards [hs, self_mem_nhdsWithin] with ε hs' hε
    filter_upwards [symbolRow_projected (u := u) ho hA hae hχ he'] with x hx
    exact congrArg₂ (· - ·)
      (moll_projected ho hA ham ha2 hχ hρ hc (hOη.trans hi) heq hε hs' x) hx

open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

/-- A one-form represented by coordinate covectors on overlapping holomorphic
patches. The change of coordinates is imposed only almost everywhere. -/
def Compatible (u : OneForm n Y) : Prop :=
  ∀ c d : Patch n Y, SmoothPatch c → SmoothPatch d → ∀ᵐ x ∂chartLebesgue n,
    x ∈ c.dom → c.param x ∈ chartSet d → ∀ v,
      u d (changeParam c d x) (fderiv ℝ (changeParam c d) x v) = u c x v

def chartCut (A : AtlasPartition n Y) (p : A.points) : Coord n → ℝ :=
  (A.chart p).dom.indicator (A.weight p ∘ (A.chart p).param)

open scoped Classical in
def onOverlap₁ (c d : Patch n Y) (b : Coord n → Covector n) (x v : Coord n) : ℝ :=
  if c.param x ∈ chartSet d then
    b (changeParam c d x) (fderiv ℝ (changeParam c d) x v) else 0

open scoped Classical in
def onOverlap₂ (c d : Patch n Y) (s : Coord n → Bilinear n) (x v w : Coord n) : ℝ :=
  if c.param x ∈ chartSet d then
    s (changeParam c d x) (fderiv ℝ (changeParam c d) x v)
      (fderiv ℝ (changeParam c d) x w) else 0

variable [T2Space Y]

private lemma outside_weight (A : AtlasPartition n Y) (p : A.points)
    {c : Patch n Y} {x : Coord n} (hx : x ∈ c.dom)
    (hn : c.param x ∉ chartSet (A.chart p)) :
    fderiv ℝ (A.weight p ∘ c.param) x = 0 := by
  let d := A.chart p
  let K := d.param '' tsupport (chartCut A p)
  have htest : Test d (chartCut A p) := A.local_spec p
  have hc : IsCompact K := htest.2.1.isCompact.image_of_continuousOn
    (fun z hz => (d.hol z (htest.2.2 hz)).continuousAt.continuousWithinAt)
  have hne : c.param x ∉ K := by
    rintro ⟨z,hz,he⟩
    exact hn ⟨z,htest.2.2 hz,he⟩
  have he : A.weight p ∘ c.param =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(c.hol x hx).continuousAt (hc.isClosed.isOpen_compl.mem_nhds hne)] with y hy
    by_cases h : c.param y ∈ chartSet d
    · obtain ⟨z,hz,hzy⟩ := h
      have hnot : z ∉ tsupport (chartCut A p) := fun h => hy ⟨z,h,hzy⟩
      have hzero := image_eq_zero_of_notMem_tsupport hnot
      change d.dom.indicator (A.weight p ∘ d.param) z = 0 at hzero
      rw [indicator_of_mem hz,Function.comp_apply,hzy] at hzero
      exact hzero
    · exact A.supp p _ h
  rw [he.fderiv_eq]
  exact fderiv_const_apply _

omit [T2Space Y] in
private lemma overlap_weight (A : AtlasPartition n Y) (p : A.points)
    {c : Patch n Y} (hc : SmoothPatch c) {x : Coord n} (hx : x ∈ c.dom)
    (hi : c.param x ∈ chartSet (A.chart p)) :
    chartCut A p (changeParam c (A.chart p) x) = A.weight p (c.param x) ∧
    ∀ v, fderiv ℝ (chartCut A p) (changeParam c (A.chart p) x)
      (fderiv ℝ (changeParam c (A.chart p)) x v) =
        fderiv ℝ (A.weight p ∘ c.param) x v := by
  let d := A.chart p
  have hv (y : Coord n) (h : c.param y ∈ chartSet d) :
      chartCut A p (changeParam c d y) = A.weight p (c.param y) := by
    change d.dom.indicator (A.weight p ∘ d.param) (reader d (c.param y)) = _
    rw [indicator_of_mem (readSpec d h).1,Function.comp_apply,(readSpec d h).2.1]
  have he : chartCut A p ∘ changeParam c d =ᶠ[𝓝 x] A.weight p ∘ c.param := by
    filter_upwards [(c.hol x hx).continuousAt (d.openImage.mem_nhds hi)] with y hy
    exact hv _ hy
  have hd : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ (changeParam c d) x :=
    ((A.smooth_chart p).2.contMDiffAt (d.openImage.mem_nhds hi)).comp x
      (hc.1.contMDiffAt (c.openDom.mem_nhds hx))
  have ht : ContDiffAt ℂ ∞ (changeParam c d) x := contMDiffAt_iff_contDiffAt.mp hd
  have hf : DifferentiableAt ℝ (changeParam c d) x :=
    (ht.restrict_scalars ℝ).differentiableAt (by simp)
  have hw : ContDiff ℝ ∞ (chartCut A p) := (A.local_spec p).1
  refine ⟨hv x hi,fun v => ?_⟩
  rw [← he.fderiv_eq, fderiv_comp x (hw.differentiable (by simp) _) hf]
  rfl

/-- After pulling zero extensions to any one smooth chart the localized
inputs add up to the original form and the commutator terms cancel. -/
def PatchCancellation (A : AtlasPartition n Y) (u : OneForm n Y) : Prop :=
  ∀ c : Patch n Y, SmoothPatch c → ∀ᵐ x ∂chartLebesgue n, x ∈ c.dom →
    (∀ v, (∑ p : A.points, onOverlap₁ c (A.chart p)
       (fun z => chartCut A p z • u (A.chart p) z) x v) = u c x v) ∧
    (∀ v w, (∑ p : A.points, onOverlap₂ c (A.chart p)
       (cutExterior (chartCut A p) (u (A.chart p))) x v w) = 0)

theorem patchCancellation (A : AtlasPartition n Y) {u : OneForm n Y}
    (hu : Compatible u) : PatchCancellation A u := by
  intro c hc
  have ht := ae_all_iff.mpr (fun p => hu c (A.chart p) hc (A.smooth_chart p))
  filter_upwards [ht] with x hx h
  constructor
  · intro v
    calc
      _ = ∑ p : A.points, A.weight p (c.param x) * u c x v := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold onOverlap₁
        split
        next hi =>
          rw [smul_apply, (overlap_weight A p hc h hi).1, hx p h hi v]
          rfl
        next hn => rw [A.supp p _ hn, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, A.partition, one_mul]
  · intro v w
    calc
      _ = ∑ p : A.points, (fderiv ℝ (A.weight p ∘ c.param) x v * u c x w -
          fderiv ℝ (A.weight p ∘ c.param) x w * u c x v) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold onOverlap₂
        split
        next hi =>
          have hd := (overlap_weight A p hc h hi).2
          simp only [cutExterior, altJet_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, smul_eq_mul, hd, hx p h hi]
        next hn => simp [outside_weight A p h hn]
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          A.derivative c hc x h v, A.derivative c hc x h w]
        simp

/-- The atlas, the common compact supports, adapted frames, approximating
one-forms and the cancellation after change of chart are all constructed,
not assumed. -/
theorem atlasApproximation [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [BorelSpace Y]
    {om : Forms n Y} (ho : Kahler om) {u : OneForm n Y}
    (hu : Compatible u)
    (hl : ∀ c : Patch n Y, SmoothPatch c → ∀ K, IsCompact K → K ⊆ c.dom →
      MemLp (u c) 2 ((chartLebesgue n).restrict K))
    (ht : Primitive om u) (ha : TypeOneOne u) :
    ∃ (A : AtlasPartition n Y) (e : A.points → Coord n → Fin n → Coord n)
      (K : A.points → Set (Coord n)) (b : A.points → ℝ → Coord n → Covector n),
      (∀ p, PatchApproximation om u (A.chart p) (chartCut A p) (e p) (K p) (b p)) ∧
      PatchCancellation A u := by
  obtain ⟨A⟩ := finiteAtlasPartition n Y
  have hχ (p : A.points) : Test (A.chart p) (chartCut A p) := A.local_spec p
  choose e K b hb using fun p : A.points => patchApproximation ho ht ha (hχ p)
    (hl _ (A.smooth_chart p) _ (hχ p).2.1.isCompact (hχ p).2.2)
  exact ⟨A,e,K,b,hb,patchCancellation A hu⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
