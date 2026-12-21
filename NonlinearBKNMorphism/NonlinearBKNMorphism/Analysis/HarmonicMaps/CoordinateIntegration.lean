import NonlinearBKNMorphism.Analysis.HarmonicMaps.ImmersionSecondFormNormality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv 2602.13838v3, §5, first variation of the equivariant
energy. This file supplies the integration and localization arguments
on a Riemannian coordinate atlas of arbitrary finite dimension.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

variable {X : Type*} [TopologicalSpace X]

def Off (K : Set X) (f : X → ℝ) : Prop := ∀ x, x ∉ K → f x = 0

def Inside (f : X → ℝ) (U : Set X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ Off K f

lemma germContinuous {Z : Type*} [TopologicalSpace Z] {x : X} {f g : X → Z}
    (hf : ContinuousAt f x) (he : f =ᶠ[𝓝 x] g) : ContinuousAt g x := by
  change Tendsto g (𝓝 x) (𝓝 (g x))
  rw [← he.eq_of_nhds]
  exact hf.tendsto.congr' he

lemma nearby {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, p z := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (show {y | p y} ∈ 𝓝 x from h)
  filter_upwards [ho.mem_nhds hx] with y hy
  filter_upwards [ho.mem_nhds hy] with z hz
  exact hU hz

lemma offGerm [T2Space X] {K : Set X} {f : X → ℝ} (hK : IsCompact K)
    (hf : Off K f) {x : X} (hx : x ∉ K) : f =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact hf y hy

lemma compactSupport [T2Space X] {K : Set X} {f : X → ℝ} (hK : IsCompact K)
    (hf : Off K f) : HasCompactSupport f := by
  change IsCompact (closure (Function.support f))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra h
  exact hx (hf x h)

lemma compactContinuous [T2Space X] {K : Set X} {f : X → ℝ} (hK : IsCompact K)
    (hf : Off K f) (hc : ∀ x ∈ K, ContinuousAt f x) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ K
  · exact hc x hx
  · exact germContinuous continuousAt_const (offGerm hK hf hx).symm

section Calculus
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma germSmooth {f g : E → B} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (he : g =ᶠ[𝓝 x] f) : ContDiffAt ℝ ∞ g x := by
  first | exact hf.congr_of_eventuallyEq he | exact hf.congr_of_eventuallyEq he.symm

lemma dirSmooth {f : E → B} {x : E} (hf : ContDiffAt ℝ ∞ f x) (a : E) :
    ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z a) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma cdSum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ i, f i y) x := by
  classical
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (contDiffAt_const (c := (0 : ℝ)) : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma dSum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {p : ι → ℝ} {x : ℝ}
    (h : ∀ i, HasDerivAt (f i) (p i) x) :
    HasDerivAt (fun y => ∑ i, f i y) (∑ i, p i) x := by
  classical
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasDerivAt_const x (0 : ℝ)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma lineHas {f : E → B} (x a : E) (t : ℝ)
    (hf : DifferentiableAt ℝ f (x + t • a)) :
    HasDerivAt (fun r : ℝ => f (x + r • a)) (fderiv ℝ f (x + t • a) a) t := by
  have h : HasDerivAt (fun r : ℝ => x + r • a) a t := by
    simpa using (((hasDerivAt_id' t).smul_const a).const_add x)
  exact hf.hasFDerivAt.comp_hasDerivAt t h

lemma dirHas {f : E → B} {x : E} (hf : DifferentiableAt ℝ f x) (a : E) :
    HasDerivAt (fun r : ℝ => f (x + r • a)) (fderiv ℝ f x a) 0 := by
  have h : DifferentiableAt ℝ f (x + (0 : ℝ) • a) := by simpa using hf
  simpa only [zero_smul,add_zero] using lineHas x a 0 h

lemma dirSum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) (a : E) :
    fderiv ℝ (fun y => ∑ i, f i y) x a = ∑ i, fderiv ℝ (f i) x a := by
  exact (dirHas ((cdSum h).differentiableAt (by simp)) a).unique
    (dSum (f := fun i t => f i (x + t • a))
      (p := fun i => fderiv ℝ (f i) x a)
      (fun i => dirHas ((h i).differentiableAt (by simp)) a))

lemma dirMul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    fderiv ℝ (fun y => f y * g y) x a =
      fderiv ℝ f x a * g x + f x * fderiv ℝ g x a := by
  change fderiv ℝ (f * g) x a = _
  simpa only [zero_smul,add_zero] using
    (dirHas (hf.mul hg) a).unique ((dirHas hf a).mul (dirHas hg a))

lemma zeroDir {f : E → ℝ} {x : E} (hf : f =ᶠ[𝓝 x] (fun _ => 0)) (a : E) :
    fderiv ℝ f x a = 0 := by
  rw [hf.fderiv_eq]
  simp

end Calculus

variable {d : ℕ}

def axis (i : Fin d) : Rn d := Pi.single i 1

private lemma integrableTranslate {f : Rn d → ℝ} {K : Set (Rn d)}
    (hc : Continuous f) (hk : IsCompact K) (hf : Off K f) (b : Rn d) :
    Integrable (fun y => f (y + b)) volume := by
  have h : Continuous (fun y : Rn d => f (y + b)) := by fun_prop
  apply h.integrable_of_hasCompactSupport
  apply compactSupport (hk.image (show Continuous (fun y : Rn d => y - b) by fun_prop))
  intro y hy
  exact hf _ (fun hmem => hy ⟨y+b,hmem,add_sub_cancel_right y b⟩)

/-- Integrating directional derivatives in a chart. Translation invariance
and the one-dimensional fundamental theorem suffice in every dimension. -/
lemma integral_directional {f : Rn d → ℝ} {K : Set (Rn d)}
    (hk : IsCompact K) (hoff : Off K f) (hf : ∀ x, ContDiffAt ℝ ∞ f x)
    (a : Rn d) :
    Integrable (fun x => fderiv ℝ f x a) volume ∧
      (∫ x, fderiv ℝ f x a) = 0 := by
  let g := fun x => fderiv ℝ f x a
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have gc : Continuous g := continuous_iff_continuousAt.mpr fun x =>
    (dirSmooth (hf x) a).continuousAt
  have goff : Off K g := fun _ hx => zeroDir (offGerm hk hoff hx) a
  have fi := hc.integrable_of_hasCompactSupport (compactSupport hk hoff) (μ := volume)
  have gi := gc.integrable_of_hasCompactSupport (compactSupport hk goff) (μ := volume)
  refine ⟨gi,?_⟩
  let T := fun p : ℝ × Rn d => g (p.2 + p.1 • a)
  have tc : Continuous T := by dsimp [T]; fun_prop
  have ti : Integrable T ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    apply (integrable_prod_iff tc.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun t => integrableTranslate gc hk goff (t • a)
    · let gn := fun y => ‖g y‖
      change Integrable (fun t : ℝ => ∫ y : Rn d, gn (y + t • a))
        (volume.restrict (Ioc (0 : ℝ) 1))
      simp only [integral_add_right_eq_self]
      exact integrable_const _
  have slice (x : Rn d) : (∫ t in (0 : ℝ)..1, g (x + t • a)) = f (x+a) - f x := by
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (x + u • a)) (g (x + t • a)) t :=
      lineHas x a t ((hf _).differentiableAt (by simp))
    have cc : Continuous (fun t : ℝ => g (x + t • a)) := by fun_prop
    simpa only [one_smul,zero_smul,add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) (cc.intervalIntegrable _ _)
  change (∫ x, g x) = 0
  calc
    (∫ x, g x) = ∫ t in (0 : ℝ)..1, ∫ x, g (x + t • a) := by
      simp only [integral_add_right_eq_self,intervalIntegral.integral_const,sub_zero,one_smul]
    _ = ∫ x, ∫ t in (0 : ℝ)..1, g (x + t • a) := by
      simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact integral_integral_swap ti
    _ = ∫ x, f (x+a) - f x := by simp_rw [slice]
    _ = 0 := by
      rw [integral_sub (integrableTranslate hc hk hoff a) fi,
        integral_add_right_eq_self,sub_self]

lemma integralSumZero {ι : Type*} [Fintype ι] (f : ι → Rn d → ℝ)
    (h : ∀ i, Integrable (f i) volume ∧ (∫ x, f i x) = 0) :
    (∫ x, ∑ i, f i x) = 0 := by
  classical
  have aux (t : Finset ι) : Integrable (fun x => ∑ i ∈ t, f i x) volume ∧
      (∫ x, ∑ i ∈ t, f i x) = 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(h i).1.add ih.1, by rw [integral_add (h i).1 ih.1,(h i).2,ih.2,add_zero]⟩
  exact (aux Finset.univ).2

/-- A smooth Riemannian atlas in contravariant coordinates. The tensor
transformation law is written by evaluation on bilinear forms. The volume
measure is specified by its usual coordinate density on compact tests. -/
structure MetricAtlas (d : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (σ : Measure S) where
  c : S → OpenPartialHomeomorph S (Rn d)
  center : ∀ i, i ∈ (c i).source
  change : ∀ i j z, z ∈ (c i).target → (c i).symm z ∈ (c j).source →
    ContDiffAt ℝ ∞ ((c j) ∘ (c i).symm) z
  g : S → Rn d → Fin d → Fin d → ℝ
  symm : ∀ i z, z ∈ (c i).target → ∀ a b, g i z a b = g i z b a
  positive : ∀ i z, z ∈ (c i).target → ∀ v : Rn d, v ≠ 0 →
    0 < ∑ a, ∑ b, g i z a b * v a * v b
  smooth : ∀ i z, z ∈ (c i).target → ∀ a b,
    ContDiffAt ℝ ∞ (fun y => g i y a b) z
  traceChange : ∀ i j s, s ∈ (c i).source → s ∈ (c j).source →
    ∀ B : RealBil (Rn d),
      let L := fderiv ℝ ((c j) ∘ (c i).symm) (c i s)
      (∑ a, ∑ b, g i (c i s) a b * B (L (axis a)) (L (axis b))) =
        ∑ a, ∑ b, g j (c j s) a b * B (axis a) (axis b)
  rho : S → Rn d → ℝ
  rho_pos : ∀ i z, z ∈ (c i).target → 0 < rho i z
  rho_smooth : ∀ i z, z ∈ (c i).target → ContDiffAt ℝ ∞ (rho i) z
  volumeDensity : ∀ i z, z ∈ (c i).target →
    rho i z ^ 2 * Matrix.det (Matrix.of (g i z)) = 1
  integrate : ∀ i (u : S → ℝ), Continuous u → Inside u (c i).source →
    (∫ s, u s ∂σ) = ∫ z, (c i).target.indicator (fun y => rho i y * u ((c i).symm y)) z

namespace MetricAtlas
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {σ : Measure S}
    (A : MetricAtlas d σ)

def pull (i : S) (u : S → ℝ) (z : Rn d) := u ((A.c i).symm z)

def Smooth (u : S → ℝ) : Prop :=
  ∀ i z, z ∈ (A.c i).target → ContDiffAt ℝ ∞ (A.pull i u) z

lemma pullNear {i s : S} (hs : s ∈ (A.c i).source) {P : S → Prop}
    (h : ∀ᶠ y in 𝓝 s, P y) : ∀ᶠ z in 𝓝 (A.c i s), P ((A.c i).symm z) := by
  have ht := ((A.c i).symm.continuousAt ((A.c i).map_source hs)).tendsto
  rw [(A.c i).left_inv hs] at ht
  exact ht.eventually h

lemma continuous_scalar {u : S → ℝ} (hu : A.Smooth u) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hs := A.center s
  have hc := (hu s _ ((A.c s).map_source hs)).continuousAt.comp ((A.c s).continuousAt hs)
  apply germContinuous hc
  filter_upwards [(A.c s).open_source.mem_nhds hs] with y hy
  exact congrArg u ((A.c s).left_inv hy)

variable [T2Space S]

lemma bump (x : S) {O : Set S} (hO : O ∈ 𝓝 x) :
    ∃ b : S → ℝ, A.Smooth b ∧ (∀ y, 0 ≤ b y) ∧
      (b =ᶠ[𝓝 x] fun _ => 1) ∧ Inside b O := by
  let e := A.c x
  have hx : x ∈ e.source := A.center x
  have hN : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx)) (A.pullNear hx hO)
  obtain ⟨r,hr,hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  let b : ContDiffBump (e x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let L := Metric.closedBall (e x) r
  let K := e.symm '' L
  have hL : L ⊆ e.target := fun _ hy => (hrO hy).1
  have hK : IsCompact K := (isCompact_closedBall (e x) r).image_of_continuousOn
    (e.symm.continuousOn.mono hL)
  have hks : K ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hL hz)
  have hko : K ⊆ O := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hrO hz).2
  let u := e.source.indicator (fun y => b (e y))
  have hz : Off K u := by
    intro y hy
    by_cases hs : y ∈ e.source
    · change e.source.indicator _ y = 0
      rw [Set.indicator_of_mem hs]
      by_contra hn
      have hb : e y ∈ Function.support b := hn
      rw [b.support_eq] at hb
      exact hy ⟨e y,Metric.ball_subset_closedBall hb,e.left_inv hs⟩
    · simp [u,Set.indicator,hs]
  refine ⟨u,?_,?_,?_,K,hK,hko,hz⟩
  · intro j z hj
    by_cases hm : (A.c j).symm z ∈ K
    · have htr := A.change j x z hj (hks hm)
      have hbc : ContDiffAt ℝ ∞ b (e ((A.c j).symm z)) := b.contDiff.contDiffAt
      apply germSmooth (hbc.comp z htr)
      filter_upwards [((A.c j).symm.continuousAt hj).tendsto.eventually
        (e.open_source.mem_nhds (hks hm))] with w hw
      exact Set.indicator_of_mem hw (fun y : S => b (e y))
    · apply germSmooth (show ContDiffAt ℝ ∞ (fun _ : Rn d => (0 : ℝ)) z from contDiffAt_const)
      exact ((A.c j).symm.continuousAt hj).tendsto.eventually (offGerm hK hz hm)
  · intro y
    by_cases hy : y ∈ e.source
    · simp only [u,Set.indicator_of_mem hy]
      first | exact b.nonneg | exact b.nonneg _
    · simp [u,Set.indicator,hy]
  · have h : ∀ᶠ z in 𝓝 (e x), b z = 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (e x) b.rIn_pos] with z hz'
      exact b.one_of_mem_closedBall hz'
    filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx).tendsto.eventually h]
      with y hy hb
    simpa only [u,Set.indicator_of_mem hy] using hb

/-- Finite localization of a linear differential expression on its compact
support. The cutoffs are constructed above, including on a noncompact base. -/
lemma patchIntegral [BorelSpace S] [IsFiniteMeasureOnCompacts σ]
    (R : (S → ℝ) → S → ℝ) {K : Set S} (hk : IsCompact K)
    (hc : ∀ u, A.Smooth u → Continuous (R u))
    (hs : ∀ u, Off K (R u))
    (hg : ∀ u x, (u =ᶠ[𝓝 x] fun _ => 0) → R u x = 0)
    (ha : ∀ u v, A.Smooth u → A.Smooth v →
      R (fun y => u y + v y) = fun y => R u y + R v y)
    (hl : ∀ i u, A.Smooth u → Inside u (A.c i).source → (∫ x, R u x ∂σ) = 0) :
    (∫ x, R (fun _ => 1) x ∂σ) = 0 := by
  classical
  choose b hb using fun x => A.bump x ((A.c x).open_source.mem_nhds (A.center x))
  choose U hU using fun x => mem_nhds_iff.mp
    (show {y | b x y = 1} ∈ 𝓝 x from (hb x).2.2.1)
  have cover : K ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,(hU x).2.2⟩
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U (fun i => (hU i).2.1) cover
  have hint u hu : Integrable (R u) σ :=
    (hc u hu).integrable_of_hasCompactSupport (compactSupport hk (hs u))
  have aux (r : Finset S) : ∀ u, A.Smooth u →
      (∀ x ∈ K, (∃ i ∈ r, x ∈ U i) ∨ (u =ᶠ[𝓝 x] fun _ => 0)) →
      (∫ x, R u x ∂σ) = 0 := by
    induction r using Finset.induction_on with
    | empty =>
      intro u hu h
      have hr : R u = fun _ => 0 := by
        funext x
        by_cases hx : x ∈ K
        · apply hg
          rcases h x hx with he | he
          · simpa using he
          · exact he
        · exact hs u x hx
      rw [hr]
      simp
    | @insert i r hi ih =>
      intro u hu h
      let v := fun x => b i x * u x
      let w := fun x => u x - v x
      have hv : A.Smooth v := fun j z hz => ((hb i).1 j z hz).mul (hu j z hz)
      have hw : A.Smooth w := fun j z hz => (hu j z hz).sub (hv j z hz)
      obtain ⟨L,hL,hsub,hz⟩ := (hb i).2.2.2
      have hloc : Inside v (A.c i).source := by
        refine ⟨L,hL,hsub,?_⟩
        intro x hx
        simp only [v,hz x hx,zero_mul]
      have he : (fun x => v x + w x) = u := by funext x; dsimp [w]; ring
      have hr := ha v w hv hw
      rw [he] at hr
      rw [hr,integral_add (hint v hv) (hint w hw),hl i v hv hloc,zero_add]
      apply ih w hw
      intro x hx
      rcases h x hx with ⟨j,hj,hxj⟩ | hx0
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · right
          filter_upwards [(hU j).2.1.mem_nhds hxj] with y hy
          have hy' : b j y = 1 := (hU j).1 hy
          simp only [w,v,hy',one_mul,sub_self]
        · exact Or.inl ⟨j,hj,hxj⟩
      · right
        filter_upwards [hx0] with y hy
        simp only [w,v,hy,mul_zero,sub_zero]
  apply aux t (fun _ => 1) (fun _ _ _ => contDiffAt_const)
  intro x hx
  left
  simpa only [mem_iUnion,exists_prop] using ht hx

end MetricAtlas
end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
end
