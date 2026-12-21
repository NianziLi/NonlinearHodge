import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Quotient

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Algebra.LieGroups.CosetDescent

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, §5, proof of Proposition 5.28,
   near line 2219. We construct the quotient charts needed for descent.
   Averaging separates compact right cosets without first equipping the
   compact subgroup with a differentiable structure. -/

universe u

def RightInvariant {H A : Type*} [Group H] (K : Subgroup H) (f : H → A) : Prop :=
  ∀ h : H, ∀ k : K, f (h * (k : H)) = f h

section Integration

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace E H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {s : Set E} {F : E → H → B}

private def Regular (s : Set E) (F : E → H → B) : Prop :=
  ∀ a : H, ContDiffOn ℝ ∞
    (fun p : E × E => F p.1 ((chartAt E a).symm p.2))
    (s ×ˢ (chartAt E a).target)

private def firstDerivative (F : E → H → B) (x : E) (h : H) : E →L[ℝ] B :=
  fderiv ℝ (fun z => F z h) x

private theorem chartDerivative (hs : IsOpen s) (hF : Regular s F)
    (a : H) {x z : E} (hx : x ∈ s) (hz : z ∈ (chartAt E a).target) :
    HasFDerivAt (fun y => F y ((chartAt E a).symm z))
      ((fderiv ℝ (fun p : E × E => F p.1 ((chartAt E a).symm p.2)) (x,z)).comp
        (ContinuousLinearMap.inl ℝ E E)) x := by
  have hd := ((hF a).contDiffAt ((hs.prod (chartAt E a).open_target).mem_nhds
    (show (x,z) ∈ s ×ˢ (chartAt E a).target from ⟨hx,hz⟩))).differentiableAt (by simp)
  have hc : HasFDerivAt (fun _ : E => z) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const _ _
  have hi : HasFDerivAt (fun y : E => (y,z)) (ContinuousLinearMap.inl ℝ E E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hc
  exact hd.hasFDerivAt.comp x hi

private theorem firstDerivative_spec (hs : IsOpen s) (hF : Regular s F)
    {x : E} (hx : x ∈ s) (a : H) :
    HasFDerivAt (fun y => F y a) (firstDerivative F x a) x := by
  have ha := mem_chart_source E a
  have h := (chartDerivative hs hF a hx ((chartAt E a).map_source ha)).differentiableAt
  rw [(chartAt E a).left_inv ha] at h
  exact h.hasFDerivAt

private theorem regular_firstDerivative (hs : IsOpen s) (hF : Regular s F) :
    Regular s (firstDerivative F) := by
  intro a
  let g := fun p : E × E => F p.1 ((chartAt E a).symm p.2)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) (s ×ˢ (chartAt E a).target) :=
    (hF a).fderiv_of_isOpen (hs.prod (chartAt E a).open_target) (by simp)
  have hc : ContDiffOn ℝ ∞ (fun _ : E × E => ContinuousLinearMap.inl ℝ E E)
      (s ×ˢ (chartAt E a).target) := contDiffOn_const
  refine (hd.clm_comp hc).congr ?_
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  exact (chartDerivative hs hF a hx hz).fderiv

variable {T : Type*} [TopologicalSpace T]

private theorem regular_continuousAt (i : T → H) (hi : Continuous i)
    (hs : IsOpen s) (hF : Regular s F) {x : E} (hx : x ∈ s) (t : T) :
    ContinuousAt (fun p : E × T => F p.1 (i p.2)) (x,t) := by
  let e := chartAt E (i t)
  have hm : i t ∈ e.source := mem_chart_source E (i t)
  have hc : ContinuousAt (fun p : E × T => i p.2) (x,t) :=
    (hi.comp continuous_snd).continuousAt
  have he : ContinuousAt (fun p : E × T => e (i p.2)) (x,t) :=
    (e.continuousAt hm).tendsto.comp hc.tendsto
  have hpair : ContinuousAt (fun p : E × T => (p.1,e (i p.2))) (x,t) :=
    continuousAt_fst.prodMk he
  have hprod : ContinuousAt (fun p : E × E => F p.1 (e.symm p.2)) (x,e (i t)) :=
    (hF (i t)).continuousOn.continuousAt
      ((hs.prod e.open_target).mem_nhds ⟨hx,e.map_source hm⟩)
  have hh : Tendsto (fun p : E × T => F p.1 (e.symm (e (i p.2))))
      (𝓝 (x,t)) (𝓝 (F x (e.symm (e (i t))))) :=
    hprod.tendsto.comp hpair.tendsto
  have heq : (fun p : E × T => F p.1 (e.symm (e (i p.2)))) =ᶠ[𝓝 (x,t)]
      (fun p => F p.1 (i p.2)) := by
    filter_upwards [hc.tendsto.eventually (e.open_source.mem_nhds hm)] with p hp
    rw [e.left_inv hp]
  rw [e.left_inv hm] at hh
  exact hh.congr' heq

private theorem regular_continuous (i : T → H) (hi : Continuous i)
    (hs : IsOpen s) (hF : Regular s F) {x : E} (hx : x ∈ s) :
    Continuous (fun t => F x (i t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h : ContinuousAt (fun y : T => (x,y)) t :=
    continuousAt_const.prodMk continuousAt_id
  exact (regular_continuousAt i hi hs hF hx t).comp h

variable [FiniteDimensional ℝ E] [CompactSpace T] [T2Space T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  (μ : Measure T) [IsFiniteMeasure μ]

private theorem integral_derivative [CompleteSpace B] (i : T → H) (hi : Continuous i)
    (hs : IsOpen s) (hF : Regular s F) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ t, F y (i t) ∂μ)
      (∫ t, firstDerivative F x (i t) ∂μ) x := by
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hD := regular_firstDerivative hs hF
  have hcompact : IsCompact (Metric.closedBall x r ×ˢ (Set.univ : Set T)) :=
    (isCompact_closedBall x r).prod isCompact_univ
  have hc : ContinuousOn (fun p : E × T => firstDerivative F p.1 (i p.2))
      (Metric.closedBall x r ×ˢ (Set.univ : Set T)) := by
    intro p hp
    exact (regular_continuousAt i hi hs hD (hrs hp.1) p.2).continuousWithinAt
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hc
  have hint (y : E) (hy : y ∈ s) : Integrable (fun t => F y (i t)) μ :=
    (regular_continuous i hi hs hF hy).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintD : Integrable (fun t => firstDerivative F x (i t)) μ :=
    (regular_continuous i hi hs hD hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := fun y t => F y (i t))
    (F' := fun y t => firstDerivative F y (i t)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x hr) ?_ (hint x hx) hintD.aestronglyMeasurable
    ?_ (integrable_const C) ?_)
  · filter_upwards [hs.mem_nhds hx] with y hy
    exact (hint y hy).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t y hy => hC (y,t) ⟨hy,Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun t y hy => firstDerivative_spec hs hF (hrs hy) (i t)

private theorem integral_successor [CompleteSpace B] (i : T → H) (hi : Continuous i)
    (hs : IsOpen s) (hF : Regular s F) (n : ℕ)
    (hD : ContDiffOn ℝ n (fun x => ∫ t, firstDerivative F x (i t) ∂μ) s) :
    ContDiffOn ℝ (n + 1 : ℕ) (fun x => ∫ t, F x (i t) ∂μ) s := by
  let g := fun x => ∫ t, F x (i t) ∂μ
  have hd : DifferentiableOn ℝ g s := fun x hx =>
    (integral_derivative μ i hi hs hF hx).differentiableAt.differentiableWithinAt
  have hdf : ContDiffOn ℝ n (fderiv ℝ g) s :=
    hD.congr fun x hx => (integral_derivative μ i hi hs hF hx).fderiv
  change ContDiffOn ℝ (n + 1 : ℕ) g s
  simp [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs, hd, hdf]

private theorem integral_nat (i : T → H) (hi : Continuous i) (hs : IsOpen s)
    (n : ℕ) {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {G : E → H → D} (hG : Regular s G) :
    ContDiffOn ℝ n (fun x => ∫ t, G x (i t) ∂μ) s := by
  induction n generalizing D with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (integral_derivative μ i hi hs hG hx).continuousAt.continuousWithinAt
  | succ n ih =>
    exact integral_successor μ i hi hs hG n (ih (regular_firstDerivative hs hG))

private theorem integral_smooth (i : T → H) (hi : Continuous i) (hs : IsOpen s)
    {G : E → H → ℝ} (hG : Regular s G) :
    ContDiffOn ℝ ∞ (fun x => ∫ t, G x (i t) ∂μ) s := by
  rw [contDiffOn_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (integral_derivative μ i hi hs hG hx).continuousAt.continuousWithinAt
  | succ n =>
    exact integral_successor μ i hi hs hG n
      (integral_nat μ i hi hs n (regular_firstDerivative hs hG))

variable [Group H] [IsTopologicalGroup H] [IsManifold 𝓘(ℝ,E) ∞ H]
  [LieGroup 𝓘(ℝ,E) ∞ H]

private theorem average_smooth (i : T → H) (hi : Continuous i)
    {b : H → ℝ} (hb : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ b) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun h => ∫ t, b (h * i t) ∂μ) := by
  intro a
  let e := chartAt E a
  have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have hr : Regular e.target (fun z h => b (e.symm z * h)) := by
    intro k
    let c := chartAt E k
    have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    apply contMDiffOn_iff_contDiffOn.mp
    intro p hp
    have h₁ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (fun z : E × E => z.1) p :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (fun z : E × E => z.2) p :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
    have hl := (he.contMDiffAt (e.open_target.mem_nhds hp.1)).comp p h₁
    have ht := (hc.contMDiffAt (c.open_target.mem_nhds hp.2)).comp p h₂
    exact ((hb _).comp p (hl.mul ht)).contMDiffWithinAt
  have ha : a ∈ e.source := mem_chart_source E a
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞
      (fun z => ∫ t, b (e.symm z * i t) ∂μ) (e a) :=
    contMDiffAt_iff_contDiffAt.mpr ((integral_smooth μ i hi e.open_target hr).contDiffAt
      (e.open_target.mem_nhds (e.map_source ha)))
  have h₂ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source :=
    contMDiffOn_chart
  apply (h₁.comp a (h₂.contMDiffAt (e.open_source.mem_nhds ha))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds ha] with z hz
  change (∫ t, b (z * i t) ∂μ) = ∫ t, b (e.symm (e z) * i t) ∂μ
  rw [e.left_inv hz]

end Integration

/-- Smooth invariant real functions separate distinct compact right cosets. -/
theorem separateCosets {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace E H] [IsManifold 𝓘(ℝ,E) ∞ H] [LieGroup 𝓘(ℝ,E) ∞ H]
    (K : Subgroup H) [CompactSpace K] (x y : H)
    (hne : (QuotientGroup.mk x : H ⧸ K) ≠ QuotientGroup.mk y) :
    ∃ f : H → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f ∧ RightInvariant K f ∧ f x ≠ f y := by
  letI : SecondCountableTopology K :=
    (show Topology.IsInducing (Subtype.val : K → H) from ⟨rfl⟩).secondCountableTopology
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let S := Set.range (fun k : K => y * (k : H))
  have hc : IsClosed S :=
    (isCompact_range (show Continuous (fun k : K => y * (k : H)) from
      continuous_const.mul continuous_subtype_val)).isClosed
  have hout : x ∈ Sᶜ := by
    rintro ⟨k,rfl⟩
    apply hne
    symm
    rw [QuotientGroup.eq, inv_mul_cancel_left]
    exact k.property
  obtain ⟨b,_,hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) x).mem_iff.mp
      (hc.isOpen_compl.mem_nhds hout)
  have hsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun z => b z) := b.contMDiff
  let f : H → ℝ := fun h => ∫ k : K, b (h * (k : H)) ∂μ
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f :=
    average_smooth μ (Subtype.val : K → H) continuous_subtype_val hsm
  have hinv : RightInvariant K f := by
    intro h k
    unfold f
    simp only [mul_assoc]
    exact integral_mul_left_eq_self (μ := μ) (fun z : K => b (h * (z : H))) k
  have hy : f y = 0 := by
    have hz : ∀ k : K, b (y * (k : H)) = 0 := by
      intro k
      by_contra hn
      have ht : y * (k : H) ∈ tsupport (fun z => b z) :=
        subset_closure (show y * (k : H) ∈ Function.support (fun z => b z) from hn)
      exact hb ht ⟨k,rfl⟩
    simp only [f, hz, integral_zero]
  have hx : 0 < f x := by
    have hcont : Continuous (fun k : K => b (x * (k : H))) :=
      hsm.continuous.comp (continuous_const.mul continuous_subtype_val)
    have hint : Integrable (fun k : K => b (x * (k : H))) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnonneg (k : K) : 0 ≤ b (x * (k : H)) := b.nonneg
    apply (integral_pos_iff_support_of_nonneg hnonneg hint).mpr
    have ho : IsOpen (Function.support (fun k : K => b (x * (k : H)))) :=
      isOpen_ne_fun hcont continuous_const
    apply ho.measure_pos μ
    refine ⟨1,?_⟩
    change b (x * (1 : H)) ≠ 0
    rw [mul_one]
    exact (show x ∈ Function.support (fun z => b z) from
      mem_of_mem_nhds b.support_mem_nhds)
  exact ⟨f,hf,hinv,by rw [hy]; exact ne_of_gt hx⟩

end ComplexFiberBundle.Algebra.LieGroups.CosetDescent

end
