import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberKahlerDescent
import ComplexFiberBundle.Geometry.HarmonicMetrics.AdaptedMetric
import ComplexFiberBundle.Geometry.HiggsBundles.AdmissibleFlatMorphism

/-!
Li–Sheng, arXiv 2602.13838v3, Proposition 5.28, first step of the
proof at line 2219.

We use the holomorphic-disc characterization of biholomorphisms in
finite-dimensional complex charts. A tensor is tested on two disc
velocities at a common point. Affine discs in a chart realize every
tangent vector.

The compactness argument takes pointwise limits of pairs of mutually
inverse maps. Local metric bounds give joint convergence. The
one-variable holomorphic limit theorem then passes both disc velocities
through the limit. Finally the two closed embeddings give compactness
in the identity component and in the subgroup.

The specialization uses the faithful reductive algebraic presentations
of Definition 5.20 and a jointly holomorphic group action. An arbitrary
real Kähler form is converted explicitly to the project's tensor type.
-/

noncomputable section

namespace NzLean.NonlinearHarmonicMetrics.CompactMetricStabilizer

open Set Filter Metric Topology
open scoped Topology Manifold ContDiff

set_option maxHeartbeats 2700000

private lemma pairLimit {A : Type*} {B : Type*} {D : Type*}
    {l : Filter A} {m : Filter B} {n : Filter D}
    {f : A → B} {g : A → D} (hf : Tendsto f l m) (hg : Tendsto g l n) :
    Tendsto (fun a => (f a,g a)) l (m ×ˢ n) := by
  intro U hU
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_prod_iff.mp hU
  have hv : ∀ᶠ a in l, f a ∈ V := hf hV
  have hw : ∀ᶠ a in l, g a ∈ W := hg hW
  change ∀ᶠ a in l, (f a,g a) ∈ U
  filter_upwards [hv,hw] with a ha hb
  exact hVW ⟨ha,hb⟩

private lemma eventuallyOnCompact {A : Type*} {B : Type*}
    [TopologicalSpace B] {l : Filter A} {s : Set B} (hs : IsCompact s)
    {P : A → B → Prop}
    (h : ∀ b ∈ s, ∀ᶠ t in l ×ˢ 𝓝 b, P t.1 t.2) :
    ∀ᶠ a in l, ∀ b ∈ s, P a b := by
  classical
  have aux : ∀ b : s, ∃ U : Set B, IsOpen U ∧ b.1 ∈ U ∧
      ∀ᶠ a in l, ∀ y ∈ U, P a y := by
    intro b
    obtain ⟨V,hV,W,hW,hVW⟩ := mem_prod_iff.mp (h b.1 b.2)
    obtain ⟨U,hUW,hU,hb⟩ := _root_.mem_nhds_iff.mp hW
    refine ⟨U,hU,hb,?_⟩
    filter_upwards [hV] with a ha y hy
    exact hVW (show (a,y) ∈ V ×ˢ W from ⟨ha,hUW hy⟩)
  choose U ho hm he using aux
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U ho
    (fun b hb => mem_iUnion.mpr ⟨⟨b,hb⟩,hm ⟨b,hb⟩⟩)
  have fin : ∀ k : Finset s, ∀ᶠ a in l, ∀ b ∈ k, ∀ y ∈ U b, P a y := by
    intro k
    induction k using Finset.induction_on with
    | empty => simp
    | @insert b k _ ih =>
      filter_upwards [he b,ih] with a ha hk c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ha
      · exact hk c hc
  filter_upwards [fin t] with a ha y hy
  obtain ⟨b,hb⟩ := mem_iUnion.mp (ht hy)
  obtain ⟨hbt,hy'⟩ := mem_iUnion.mp hb
  exact ha b hbt y hy'

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma smallStep {f : ℂ → E} {z : ℂ} {v : E} {d : ℝ}
    (h : HasDerivAt f v z) (hv : ‖v‖ < d) :
    ∀ᶠ w in 𝓝 z, ‖f w - f z‖ ≤ d * ‖w - z‖ := by
  have ho := (hasFDerivAt_iff_isLittleO.mp h.hasFDerivAt).def (sub_pos.mpr hv)
  filter_upwards [ho] with w hw
  change ‖f w - f z - (w - z) • v‖ ≤ (d - ‖v‖) * ‖w - z‖ at hw
  calc
    ‖f w - f z‖ = ‖f w - f z - (w - z) • v + (w - z) • v‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖f w - f z - (w - z) • v‖ + ‖(w - z) • v‖ := norm_add_le _ _
    _ ≤ (d - ‖v‖) * ‖w - z‖ + ‖w - z‖ * ‖v‖ :=
      add_le_add hw (le_of_eq (norm_smul _ _))
    _ = d * ‖w - z‖ := by ring

/-- Continue a disc along the real unit interval while its target
coordinate derivative has norm strictly below the available margin. -/
private lemma keepInBall [ProperSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (b : OpenPartialHomeomorph M E) (F : ℂ → M)
    {y : E} {d : ℝ} (hd : 0 < d)
    (ht : closedBall y (d + d) ⊆ b.target)
    (h0 : F 0 ∈ b.source ∧ dist (b (F 0)) y ≤ d)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt F (t : ℂ))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, F (t : ℂ) ∈ b.source →
      b (F (t : ℂ)) ∈ closedBall y (d + d) →
      ∃ v : E, HasDerivAt (fun w => b (F w)) v (t : ℂ) ∧ ‖v‖ < d) :
    F 1 ∈ b.symm '' closedBall y (d + d) := by
  let D := Icc (0 : ℝ) 1 ×ˢ closedBall y (d + d)
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp
    (isCompact_Icc.prod (isCompact_closedBall y (d + d)))
  let τ := fun p : D => p.1.1
  let V := fun p : D => p.1.2
  have ct : Continuous τ := continuous_fst.comp continuous_subtype_val
  have cv : Continuous V := continuous_snd.comp continuous_subtype_val
  have c₁ : Continuous (fun p : D => F (τ p : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hτ : ContinuousAt (fun q : D => (τ q : ℂ)) p :=
      (Complex.continuous_ofReal.comp ct).continuousAt
    exact (hc (τ p) p.2.1).tendsto.comp hτ.tendsto
  have c₂ : Continuous (fun p : D => b.symm (V p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hV : ContinuousAt V p := cv.continuousAt
    have hsymm : ContinuousAt b.symm (V p) :=
      b.continuousOn_symm.continuousAt (b.open_target.mem_nhds (ht p.2.2))
    exact hsymm.tendsto.comp hV.tendsto
  let S : Set D := {p | F (τ p : ℂ) = b.symm (V p) ∧
    dist (V p) y ≤ d + d * τ p}
  have hS : IsClosed S := (isClosed_eq c₁ c₂).inter
    (isClosed_le (cv.dist continuous_const)
      (continuous_const.add (continuous_const.mul ct)))
  have hne : S.Nonempty := by
    have hv : b (F 0) ∈ closedBall y (d + d) :=
      Metric.mem_closedBall.mpr (h0.2.trans (le_add_of_nonneg_right hd.le))
    refine ⟨⟨(0,b (F 0)),⟨⟨le_rfl,zero_le_one⟩,hv⟩⟩,?_⟩
    change F ((0 : ℝ) : ℂ) = b.symm (b (F 0)) ∧
      dist (b (F 0)) y ≤ d + d * 0
    rw [Complex.ofReal_zero,b.left_inv h0.1,mul_zero,add_zero]
    exact ⟨rfl,h0.2⟩
  obtain ⟨p,hp,hmax⟩ := hS.isCompact.exists_isMaxOn hne ct.continuousOn
  have hpτ : τ p ∈ Icc (0 : ℝ) 1 := p.2.1
  have hpv : V p ∈ closedBall y (d + d) := p.2.2
  have he : F (τ p : ℂ) = b.symm (V p) := hp.1
  have hdist : dist (V p) y ≤ d + d * τ p := hp.2
  by_cases done : τ p = 1
  · refine ⟨V p,hpv,?_⟩
    rw [done,Complex.ofReal_one] at he
    exact he.symm
  have hsrc : F (τ p : ℂ) ∈ b.source := by
    rw [he]
    exact b.map_target (ht hpv)
  have heq : b (F (τ p : ℂ)) = V p := by rw [he,b.right_inv (ht hpv)]
  obtain ⟨v,hv,hvd⟩ := hb _ hpτ hsrc (by rwa [heq])
  have hτ : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (τ p)) (𝓝 (τ p : ℂ)) :=
    Complex.continuous_ofReal.continuousAt
  have hbound := hτ.eventually (smallStep hv hvd)
  have hsource : Filter.Eventually (fun t : ℝ => F (t : ℂ) ∈ b.source)
      (𝓝 (τ p)) :=
    ((hc _ hpτ).tendsto.comp hτ) (b.open_source.mem_nhds hsrc)
  have hright : Filter.Eventually (fun t : ℝ => τ p < t) (𝓝[>] (τ p)) :=
    self_mem_nhdsWithin
  have hleft : Filter.Eventually (fun t : ℝ => t < 1) (𝓝 (τ p)) :=
    Iio_mem_nhds (lt_of_le_of_ne hpτ.2 done)
  obtain ⟨t,hpt,ht1,hFt,hbt⟩ :=
    (hright.and ((hleft.and (hsource.and hbound)).filter_mono
      nhdsWithin_le_nhds)).exists
  let w := b (F (t : ℂ))
  change ‖w - b (F (τ p : ℂ))‖ ≤ d * ‖(t : ℂ) - (τ p : ℂ)‖ at hbt
  rw [heq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hpt)] at hbt
  have hw : dist w y ≤ d + d * t := by
    calc
      dist w y ≤ dist w (V p) + dist (V p) y := dist_triangle _ _ _
      _ ≤ d * (t - τ p) + (d + d * τ p) :=
        add_le_add (by rwa [dist_eq_norm]) hdist
      _ = d + d * t := by ring
  have hwball : w ∈ closedBall y (d + d) :=
    Metric.mem_closedBall.mpr
      (hw.trans (add_le_add le_rfl (mul_le_of_le_one_right hd.le ht1.le)))
  let q : D := ⟨(t,w),⟨⟨hpτ.1.trans hpt.le,ht1.le⟩,hwball⟩⟩
  have hq : q ∈ S := ⟨(b.left_inv hFt).symm,hw⟩
  exact (not_le.mpr hpt (hmax hq)).elim

end Segment

section Discs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Coordinate expression of a parametrized disc. Only its germ at the
specified parameter enters the definitions below. -/
def coord (E : Type*) [NormedAddCommGroup E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (p : M) (c : ℂ → M) (z : ℂ) : E := chartAt E p (c z)

/-- A germ of a holomorphic disc in the indicated chart. -/
def DiscAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (p : M) (c : ℂ → M) (t : ℂ) : Prop :=
  ∀ᶠ z in 𝓝 t, c z ∈ (chartAt E p).source ∧ ContinuousAt c z ∧
    DifferentiableAt ℂ (coord E p c) z

private lemma discHere {p : M} {c : ℂ → M} {t : ℂ}
    (h : DiscAt E p c t) :
    c t ∈ (chartAt E p).source ∧ ContinuousAt c t ∧
      DifferentiableAt ℂ (coord E p c) t := by
  unfold DiscAt at h
  exact h.self_of_nhds

private lemma discNear {p : M} {c : ℂ → M} {t : ℂ}
    (h : DiscAt E p c t) : ∀ᶠ z in 𝓝 t, DiscAt E p c z := by
  unfold DiscAt at h ⊢
  obtain ⟨s,hs,ho,ht⟩ := _root_.mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds ht] with z hz
  exact mem_of_superset (ho.mem_nhds hz) hs

/-- The disc criterion for holomorphic maps in complex charts. -/
def ChartHolomorphic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (f : M → M) : Prop :=
  ∀ (p q : M) (c : ℂ → M) (t : ℂ), DiscAt E p c t →
    f (c t) ∈ (chartAt E q).source →
    DifferentiableAt ℂ (coord E q (f ∘ c)) t

/-- Biholomorphisms with their compact-open topology. -/
abbrev HolAut (E : Type*) (M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {f : C(M,M) // ChartHolomorphic E f ∧
    ∃ j : C(M,M), ChartHolomorphic E j ∧
      Function.LeftInverse j f ∧ Function.LeftInverse f j}

private lemma discComp {f : M → M} (cf : Continuous f)
    (hf : ChartHolomorphic E f) {p q : M} {c : ℂ → M} {t : ℂ}
    (hc : DiscAt E p c t) (hq : f (c t) ∈ (chartAt E q).source) :
    DiscAt E q (f ∘ c) t := by
  have he : ∀ᶠ z in 𝓝 t, f (c z) ∈ (chartAt E q).source :=
    (cf.continuousAt.tendsto.comp (discHere hc).2.1.tendsto)
      ((chartAt E q).open_source.mem_nhds hq)
  unfold DiscAt
  filter_upwards [discNear hc,he] with z hz hs
  exact ⟨hs,cf.continuousAt.tendsto.comp (discHere hz).2.1.tendsto,
    hf p q c z hz hs⟩

/-- The chart disc through a coordinate point with prescribed velocity. -/
private lemma affineDisc (p : M) (x u : E) {t : ℂ}
    (ht : x + t • u ∈ (chartAt E p).target) :
    let c := fun z : ℂ => (chartAt E p).symm (x + z • u)
    DiscAt E p c t ∧ coord E p c t = x + t • u ∧
      deriv (coord E p c) t = u := by
  let b := chartAt E p
  let r := fun z : ℂ => x + z • u
  let c := fun z : ℂ => b.symm (r z)
  have dr (z : ℂ) : HasDerivAt r u z := by
    simpa only [r,one_smul] using ((hasDerivAt_id' z).smul_const u).const_add x
  have ev (z : ℂ) (hz : r z ∈ b.target) : ∀ᶠ w in 𝓝 z, r w ∈ b.target :=
    (dr z).continuousAt.tendsto (b.open_target.mem_nhds hz)
  have dc (z : ℂ) (hz : r z ∈ b.target) : HasDerivAt (coord E p c) u z := by
    apply (dr z).congr_of_eventuallyEq
    filter_upwards [ev z hz] with w hw
    exact b.right_inv hw
  change DiscAt E p c t ∧ coord E p c t = r t ∧ deriv (coord E p c) t = u
  refine ⟨?_,b.right_inv ht,(dc t ht).deriv⟩
  unfold DiscAt
  filter_upwards [ev t ht] with z hz
  have cb : ContinuousAt b.symm (r z) :=
    b.continuousOn_symm.continuousAt (b.open_target.mem_nhds hz)
  exact ⟨b.map_target hz,cb.tendsto.comp (dr z).continuousAt.tendsto,
    (dc z hz).differentiableAt⟩

/-- Evaluation of a real two-tensor on tangent vectors represented by
two complex discs and scalar tangent vectors in their parameter planes. -/
def tensorValue (B : M → E → E → E → ℝ) (p : M)
    (c d : ℂ → M) (t a b : ℂ) : ℝ :=
  B p (coord E p c t) (a • deriv (coord E p c) t)
    (b • deriv (coord E p d) t)

/-- Equality of the pullback tensor with the original tensor. The two
curves have a common base point and independently variable velocities. -/
def PreservesTensor (B : M → E → E → E → ℝ) (f : M → M) : Prop :=
  ∀ (p q : M) (c d : ℂ → M) (t : ℂ), DiscAt E p c t → DiscAt E p d t →
    c t = d t → f (c t) ∈ (chartAt E q).source → ∀ a b : ℂ,
    tensorValue B q (f ∘ c) (f ∘ d) t a b = tensorValue B p c d t a b

def fundamental (B : M → E → E → E → ℝ) (p : M) (z u v : E) : ℝ :=
  B p z (Complex.I • u) v

lemma preserves_fundamental_iff (B : M → E → E → E → ℝ) (f : M → M) :
    PreservesTensor (fundamental B) f ↔ PreservesTensor B f := by
  constructor
  · intro h p q c d t hc hd he hq a b
    have h' := h p q c d t hc hd he hq ((-Complex.I) * a) b
    simpa only [tensorValue,fundamental,smul_smul,← mul_assoc,mul_neg,
      Complex.I_mul_I,neg_neg,one_mul] using h'
  · intro h p q c d t hc hd he hq a b
    simpa only [tensorValue,fundamental,smul_smul] using
      h p q c d t hc hd he hq (Complex.I * a) b

private lemma inverse_preserves {B : M → E → E → E → ℝ} {f j : M → M}
    (hj : ChartHolomorphic E j) (cj : Continuous j)
    (hfj : Function.LeftInverse f j) (hp : PreservesTensor B f) :
    PreservesTensor B j := by
  intro p q c d t hc hd he hq a b
  have hqd : j (d t) ∈ (chartAt E q).source := by rwa [← he]
  have hc' := discComp cj hj hc hq
  have hd' := discComp cj hj hd hqd
  have hs : f ((j ∘ c) t) ∈ (chartAt E p).source := by
    change f (j (c t)) ∈ (chartAt E p).source
    rw [hfj (c t)]
    exact (discHere hc).1
  have h := hp q p (j ∘ c) (j ∘ d) t hc' hd' (congrArg j he) hs a b
  have h₁ : f ∘ (j ∘ c) = c := funext fun z => hfj (c z)
  have h₂ : f ∘ (j ∘ d) = d := funext fun z => hfj (d z)
  rw [h₁,h₂] at h
  exact h.symm

/-- In holomorphic coordinates the metric is smooth, real bilinear,
symmetric, positive and J-invariant. The last equation is the cyclic
formula for the exterior derivative of its fundamental form. -/
def KahlerCoefficients (B : M → E → E → E → ℝ) : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  ∀ (p : M) (z : E), z ∈ (chartAt E p).target →
    (∀ u v : E, ContDiffAt ℝ ∞
      (fun t : E × E × E => B p t.1 t.2.1 t.2.2) (z,u,v)) ∧
    (∀ u v w : E, B p z (u + v) w = B p z u w + B p z v w) ∧
    (∀ (a : ℝ) (u v : E), B p z (a • u) v = a * B p z u v) ∧
    (∀ u v : E, B p z u v = B p z v u) ∧
    (∀ u : E, u ≠ 0 → 0 < B p z u u) ∧
    (∀ u v : E, B p z (Complex.I • u) (Complex.I • v) = B p z u v) ∧
    (∀ u v w : E,
      fderiv ℝ (fun t => fundamental B p t v w) z u +
      fderiv ℝ (fun t => fundamental B p t w u) z v +
      fderiv ℝ (fun t => fundamental B p t u v) z w = 0)

private def RegularMetric (B : M → E → E → E → ℝ) : Prop :=
  ∀ (p : M) (z : E), z ∈ (chartAt E p).target →
    B p z 0 0 = 0 ∧ (∀ v : E, v ≠ 0 → 0 < B p z v v) ∧
    ∀ u v : E, ContinuousAt (fun t : E × E × E => B p t.1 t.2.1 t.2.2) (z,u,v)

private lemma regular_of_kahler {B : M → E → E → E → ℝ}
    (h : KahlerCoefficients B) : RegularMetric B := by
  intro p z hz
  rcases h p z hz with ⟨hs,ha,_,_,hp,_,_⟩
  refine ⟨?_,hp,fun u v => (hs u v).continuousAt⟩
  have he := ha 0 0 0
  rw [zero_add] at he
  linarith only [he]

private def Symmetry (B : M → E → E → E → ℝ) (f : M → M) : Prop :=
  Continuous f ∧ ChartHolomorphic E f ∧ PreservesTensor B f

private def VelocityBound (B : M → E → E → E → ℝ) (p q : M)
    (C : ℝ) (x y : E) : Prop :=
  ∀ u v : E, (∀ a : ℂ, B q y (a • v) (a • v) = B p x (a • u) (a • u)) →
    ‖v‖ ≤ C * ‖u‖

variable [ProperSpace E]

/-- Positivity on the compact unit sphere controls a target velocity
in terms of its source velocity, uniformly near both coordinate points. -/
private lemma coordinateBound {B : M → E → E → E → ℝ}
    (hB : RegularMetric B) {p q : M} {x y : E}
    (hx : x ∈ (chartAt E p).target) (hy : y ∈ (chartAt E q).target) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (x,y), VelocityBound B p q C t.1 t.2 := by
  have he : ∀ᶠ t in 𝓝 (x,y) ×ˢ 𝓝 (0 : E), ∀ v ∈ sphere (0 : E) 1,
      B p t.1.1 t.2 t.2 < B q t.1.2 v v := by
    apply eventuallyOnCompact (isCompact_sphere (0 : E) 1)
    intro v hv
    have hn : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    have hv0 : v ≠ 0 := by
      intro h
      rw [h,norm_zero] at hn
      exact zero_ne_one hn
    rw [← nhds_prod_eq,← nhds_prod_eq]
    let a := (((x,y),(0 : E)),v)
    have cp : ContinuousAt (fun t : ((E × E) × E) × E =>
        (t.1.1.1,t.1.2,t.1.2)) a := by fun_prop
    have cq : ContinuousAt (fun t : ((E × E) × E) × E =>
        (t.1.1.2,t.2,t.2)) a := by fun_prop
    have h₁ : ContinuousAt (fun t : ((E × E) × E) × E =>
        B p t.1.1.1 t.1.2 t.1.2) a :=
      ((hB p x hx).2.2 0 0).tendsto.comp cp.tendsto
    have h₂ : ContinuousAt (fun t : ((E × E) × E) × E =>
        B q t.1.1.2 t.2 t.2) a :=
      ((hB q y hy).2.2 v v).tendsto.comp cq.tendsto
    have hlt : B p x 0 0 < B q y v v := by
      rw [(hB p x hx).1]
      exact (hB q y hy).2.1 v hv0
    obtain ⟨m,hm,hm'⟩ := exists_between hlt
    have hleft : ∀ᶠ t in 𝓝 a, B p t.1.1.1 t.1.2 t.1.2 < m :=
      h₁.tendsto (Iio_mem_nhds hm)
    have hright : ∀ᶠ t in 𝓝 a, m < B q t.1.1.2 t.2 t.2 :=
      h₂.tendsto (Ioi_mem_nhds hm')
    filter_upwards [hleft,hright] with t ht ht'
    exact ht.trans ht'
  obtain ⟨S,hS,T,hT,hST⟩ := mem_prod_iff.mp he
  obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨δ⁻¹,?_⟩
  filter_upwards [hS] with t ht
  intro u v huv
  apply le_of_not_gt
  intro hv
  have hn : 0 < ‖v‖ :=
    lt_of_le_of_lt (mul_nonneg (inv_pos.mpr hδ).le (norm_nonneg _)) hv
  let a : ℂ := (‖v‖ : ℂ)⁻¹
  have ha : ‖a‖ = ‖v‖⁻¹ := by simp [a]
  have hs : a • u ∈ T := by
    apply hδT
    rw [Metric.mem_ball,dist_zero_right,norm_smul,ha,inv_mul_lt_iff₀ hn,mul_comm]
    exact (inv_mul_lt_iff₀ hδ).mp hv
  have hw : a • v ∈ sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,ha,inv_mul_cancel₀ hn.ne']
  have hlt : B p t.1 (a • u) (a • u) < B q t.2 (a • v) (a • v) :=
    hST (show (t,a • u) ∈ S ×ˢ T from ⟨ht,hs⟩) _ hw
  exact (ne_of_lt hlt) (huv a).symm

variable [T2Space M]

private lemma carryLine {B : M → E → E → E → ℝ} {f : M → M}
    (hf : Symmetry B f) (x y u : M) {r d C : ℝ} (hd : 0 < d)
    (hs : ball (chartAt E x x) r ⊆ (chartAt E x).target)
    (ht : closedBall (chartAt E y y) (d + d) ⊆ (chartAt E y).target)
    (hb : ∀ z ∈ ball (chartAt E x x) r,
      ∀ w ∈ closedBall (chartAt E y y) (d + d), VelocityBound B x y C z w)
    (hstart : f x ∈ (chartAt E y).source ∧
      dist (chartAt E y (f x)) (chartAt E y y) < d)
    (hu : u ∈ (chartAt E x).source ∧
      chartAt E x u ∈ ball (chartAt E x x) r ∧
      C * ‖chartAt E x u - chartAt E x x‖ < d) :
    f u ∈ (chartAt E y).symm '' closedBall (chartAt E y y) (d + d) := by
  let a := chartAt E x
  let b := chartAt E y
  let z := a x
  let w := b y
  let v := a u - z
  let c := fun s : ℂ => a.symm (z + s • v)
  have hvr : ‖v‖ < r := by
    simpa only [Metric.mem_ball,dist_eq_norm,v,z,a] using hu.2.1
  have hz (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) :
      z + (t : ℂ) • v ∈ ball z r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.2) hvr
  have hc (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) :
      DiscAt E x c (t : ℂ) ∧ coord E x c (t : ℂ) = z + (t : ℂ) • v ∧
      deriv (coord E x c) (t : ℂ) = v :=
    affineDisc x z v (hs (hz t h))
  have c0 : c 0 = x := by
    change a.symm (z + (0 : ℂ) • v) = x
    rw [zero_smul,add_zero]
    exact a.left_inv (mem_chart_source E x)
  have c1 : c 1 = u := by
    change a.symm (z + (1 : ℂ) • (a u - z)) = u
    rw [one_smul,add_comm,sub_add_cancel]
    exact a.left_inv hu.1
  have hh : (f ∘ c) 1 ∈ b.symm '' closedBall w (d + d) := by
    refine keepInBall b (f ∘ c) hd ht ?_ ?_ ?_
    · change f (c 0) ∈ b.source ∧ dist (b (f (c 0))) w ≤ d
      rw [c0]
      exact ⟨hstart.1,hstart.2.le⟩
    · intro t h
      exact hf.1.continuousAt.tendsto.comp (discHere (hc t h).1).2.1.tendsto
    · intro t h hsrc hmem
      obtain ⟨hdisc,hcoord,hvel⟩ := hc t h
      have hD := hf.2.1 x y c (t : ℂ) hdisc hsrc
      refine ⟨deriv (coord E y (f ∘ c)) (t : ℂ),hD.hasDerivAt,?_⟩
      have hbound := hb _ (hz t h) _ hmem
      apply lt_of_le_of_lt (hbound v (deriv (coord E y (f ∘ c)) (t : ℂ)) ?_) hu.2.2
      intro k
      have he := hf.2.2 x y c c (t : ℂ) hdisc hdisc rfl hsrc k k
      unfold tensorValue at he
      rw [hcoord,hvel] at he
      exact he
  change f (c 1) ∈ b.symm '' closedBall w (d + d) at hh
  rw [c1] at hh
  exact hh

variable {ι : Type*} {l : Filter ι}

/-- Local equicontinuity, including a closed target neighborhood that
can be used when taking pointwise limits. -/
private lemma control {B : M → E → E → E → ℝ} (hB : RegularMetric B)
    {F : ι → M → M} (hF : ∀ᶠ i in l, Symmetry B (F i))
    {x y : M} (hxy : Tendsto (fun i => F i x) l (𝓝 y))
    {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ W : Set M, IsClosed W ∧ W ⊆ U ∧
      ∀ᶠ t in l ×ˢ 𝓝 x, F t.1 t.2 ∈ W := by
  let a := chartAt E x
  let b := chartAt E y
  let z := a x
  let w := b y
  have hx : x ∈ a.source := mem_chart_source E x
  have hy : y ∈ b.source := mem_chart_source E y
  have hz : z ∈ a.target := a.map_source hx
  have hw : w ∈ b.target := b.map_source hy
  obtain ⟨C,hC⟩ := coordinateBound hB (p := x) (q := y) hz hw
  rw [nhds_prod_eq] at hC
  obtain ⟨S,hS,T,hT,hST⟩ := mem_prod_iff.mp hC
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (a.open_target.mem_nhds hz) hS)
  have hwU : b.symm ⁻¹' U ∈ 𝓝 w := by
    apply (b.continuousOn_symm.continuousAt (b.open_target.mem_nhds hw)).tendsto
    change U ∈ 𝓝 (b.symm (b y))
    rwa [b.left_inv hy]
  obtain ⟨R,hR,hRT⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (b.open_target.mem_nhds hw) (inter_mem hT hwU))
  let d := R / 2 / 2
  have hd : 0 < d := half_pos (half_pos hR)
  have hsmall : d + d < R := by
    unfold d
    rw [add_halves]
    exact half_lt_self hR
  have htarget : closedBall w (d + d) ⊆ b.target ∩ (T ∩ (b.symm ⁻¹' U)) := by
    intro v hv
    exact hRT (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv) hsmall))
  let W := b.symm '' closedBall w (d + d)
  have hbR : closedBall w (d + d) ⊆ b.target := fun _ hv => (htarget hv).1
  have hcW : IsClosed W :=
    ((isCompact_closedBall w (d + d)).image_of_continuousOn
      (b.continuousOn_symm.mono hbR)).isClosed
  refine ⟨W,hcW,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (htarget hv).2.2
  have ca : ContinuousAt a x := a.continuousOn.continuousAt (a.open_source.mem_nhds hx)
  have cb : ContinuousAt b y := b.continuousOn.continuousAt (b.open_source.mem_nhds hy)
  have hi : ∀ᶠ i in l, F i x ∈ b.source ∧ dist (b (F i x)) w < d := by
    have hi₁ : ∀ᶠ i in l, F i x ∈ b.source := hxy (b.open_source.mem_nhds hy)
    have hi₂ : ∀ᶠ i in l, b (F i x) ∈ ball w d :=
      (cb.tendsto.comp hxy) (Metric.ball_mem_nhds w hd)
    exact hi₁.and hi₂
  have hu : ∀ᶠ u in 𝓝 x, u ∈ a.source ∧ a u ∈ ball z r ∧ C * ‖a u - z‖ < d := by
    have cc : ContinuousAt (fun u => C * ‖a u - z‖) x :=
      continuousAt_const.mul (ca.sub continuousAt_const).norm
    have he : C * ‖a x - z‖ < d := by simpa [z] using hd
    have h₁ : ∀ᶠ u in 𝓝 x, u ∈ a.source := a.open_source.mem_nhds hx
    have h₂ : ∀ᶠ u in 𝓝 x, a u ∈ ball z r :=
      ca.tendsto (Metric.ball_mem_nhds z hr)
    have h₃ : ∀ᶠ u in 𝓝 x, C * ‖a u - z‖ < d := cc.tendsto (Iio_mem_nhds he)
    exact h₁.and (h₂.and h₃)
  have evI : ∀ᶠ t in l ×ˢ 𝓝 x, Symmetry B (F t.1) ∧
      F t.1 x ∈ b.source ∧ dist (b (F t.1 x)) w < d :=
    tendsto_fst.eventually (hF.and hi)
  have evX : ∀ᶠ t in l ×ˢ 𝓝 x, t.2 ∈ a.source ∧ a t.2 ∈ ball z r ∧
      C * ‖a t.2 - z‖ < d := tendsto_snd.eventually hu
  have hs' : ball z r ⊆ a.target := fun _ hv => (hrs hv).1
  have hb (s : E) (hs : s ∈ ball z r) (v : E) (hv : v ∈ closedBall w (d + d)) :
      VelocityBound B x y C s v :=
    hST (show (s,v) ∈ S ×ˢ T from ⟨(hrs hs).2,(htarget hv).2.1⟩)
  filter_upwards [evI,evX] with t hit hut
  exact carryLine hit.1 x y t.2 hd hs' hbR hb hit.2 hut

omit [T2Space M] in
/-- Joint convergence of maps gives locally uniform convergence on a
small disc. The complex limit theorem also gives velocity convergence. -/
private lemma discLimit [l.NeBot] {F : ι → M → M} {f : M → M}
    (cf : Continuous f)
    (joint : ∀ x, Tendsto (fun t : ι × M => F t.1 t.2) (l ×ˢ 𝓝 x) (𝓝 (f x)))
    (hF : ∀ᶠ i in l, ChartHolomorphic E (F i))
    {p q : M} {c : ℂ → M} {t : ℂ}
    (hc : DiscAt E p c t) (hq : f (c t) ∈ (chartAt E q).source) :
    DifferentiableAt ℂ (coord E q (f ∘ c)) t ∧
      Tendsto (fun i => deriv (coord E q (F i ∘ c)) t) l
        (𝓝 (deriv (coord E q (f ∘ c)) t)) := by
  let b := chartAt E q
  let G := fun i => coord E q (F i ∘ c)
  let g := coord E q (f ∘ c)
  have lift (z : ℂ) (hz : DiscAt E p c z) :
      Tendsto (fun a : ι × ℂ => F a.1 (c a.2)) (l ×ˢ 𝓝 z) (𝓝 (f (c z))) :=
    (joint (c z)).comp (pairLimit tendsto_fst
      ((discHere hz).2.1.tendsto.comp tendsto_snd))
  have hev : ∀ᶠ a in l ×ˢ 𝓝 t, F a.1 (c a.2) ∈ b.source :=
    lift t hc (b.open_source.mem_nhds hq)
  obtain ⟨T,hT,V,hV,hTV⟩ := mem_prod_iff.mp hev
  let U := {z : ℂ | DiscAt E p c z ∧ f (c z) ∈ b.source}
  have hU : U ∈ 𝓝 t := by
    have he : ∀ᶠ z in 𝓝 t, f (c z) ∈ b.source :=
      (cf.continuousAt.tendsto.comp (discHere hc).2.1.tendsto)
        (b.open_source.mem_nhds hq)
    exact (discNear hc).and he
  obtain ⟨s,hsub,hs,ht⟩ := _root_.mem_nhds_iff.mp (inter_mem hU hV)
  have hconv : TendstoLocallyUniformlyOn G g l s := by
    rw [hs.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hz₁ : DiscAt E p c z := (hsub hz).1.1
    have hz₂ : f (c z) ∈ b.source := (hsub hz).1.2
    have cb : ContinuousAt b (f (c z)) :=
      b.continuousOn.continuousAt (b.open_source.mem_nhds hz₂)
    have cg : ContinuousAt g z :=
      cb.tendsto.comp (cf.continuousAt.tendsto.comp (discHere hz₁).2.1.tendsto)
    have h₁ : Tendsto (fun a : ι × ℂ => g a.2) (l ×ˢ 𝓝 z) (𝓝 (g z)) :=
      cg.tendsto.comp tendsto_snd
    have h₂ : Tendsto (fun a : ι × ℂ => G a.1 a.2) (l ×ˢ 𝓝 z) (𝓝 (g z)) :=
      cb.tendsto.comp (lift z hz₁)
    have hdist : Tendsto (fun a : ι × ℂ => dist (g a.2) (G a.1 a.2))
        (l ×ˢ 𝓝 z) (𝓝 0) := by
      simpa only [dist_self] using h₁.dist h₂
    intro W hW
    obtain ⟨ε,hε,hεW⟩ := Metric.mem_uniformity_dist.mp hW
    have he : ∀ᶠ a in l ×ˢ 𝓝 z, dist (g a.2) (G a.1 a.2) < ε :=
      hdist (Iio_mem_nhds hε)
    change ∀ᶠ a in l ×ˢ 𝓝 z, (g a.2,G a.1 a.2) ∈ W
    filter_upwards [he] with a ha
    apply hεW
    exact ha
  have hd : ∀ᶠ i in l, DifferentiableOn ℂ (G i) s := by
    filter_upwards [hF,hT] with i hi hit z hz
    have hsrc : F i (c z) ∈ b.source :=
      hTV (show (i,z) ∈ T ×ˢ V from ⟨hit,(hsub hz).2⟩)
    exact (hi p q c z (hsub hz).1.1 hsrc).differentiableWithinAt
  exact ⟨(hconv.differentiableOn hd hs).differentiableAt (hs.mem_nhds ht),
    (hconv.deriv hd hs).tendsto_at ht⟩

private lemma limitSymmetry [l.NeBot] {B : M → E → E → E → ℝ}
    (hB : RegularMetric B) {F : ι → M → M} {f : M → M}
    (hF : ∀ᶠ i in l, Symmetry B (F i))
    (hpt : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Symmetry B f ∧ ∀ x, Tendsto (fun t : ι × M => F t.1 t.2)
      (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have joint (x : M) : Tendsto (fun t : ι × M => F t.1 t.2)
      (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
    intro V hV
    obtain ⟨W,_,hWV,hW⟩ := control hB hF (hpt x) hV
    exact hW.mono fun _ h => hWV h
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x V hV
    obtain ⟨W,hclosed,hWV,hW⟩ := control hB hF (hpt x) hV
    obtain ⟨T,hT,U,hU,hTU⟩ := mem_prod_iff.mp hW
    change f ⁻¹' V ∈ 𝓝 x
    refine mem_of_superset hU ?_
    intro y hy
    apply hWV
    apply hclosed.mem_of_tendsto (hpt y)
    filter_upwards [hT] with i hi
    exact hTU (show (i,y) ∈ T ×ˢ U from ⟨hi,hy⟩)
  have hhol : ∀ᶠ i in l, ChartHolomorphic E (F i) :=
    hF.mono fun _ hi => hi.2.1
  refine ⟨⟨cf,?_,?_⟩,joint⟩
  · intro p q c t hc hq
    exact (discLimit cf joint hhol hc hq).1
  · intro p q c d t hc hd he hq a b
    have hqd : f (d t) ∈ (chartAt E q).source := by rwa [← he]
    have hdc := (discLimit cf joint hhol hc hq).2
    have hdd := (discLimit cf joint hhol hd hqd).2
    have hbase : Tendsto (fun i => coord E q (F i ∘ c) t) l
        (𝓝 (coord E q (f ∘ c) t)) :=
      ((chartAt E q).continuousOn.continuousAt
        ((chartAt E q).open_source.mem_nhds hq)).tendsto.comp (hpt (c t))
    have ha : Tendsto (fun _ : ι => a) l (𝓝 a) := tendsto_const_nhds
    have hb : Tendsto (fun _ : ι => b) l (𝓝 b) := tendsto_const_nhds
    have hargs : Tendsto (fun i => (coord E q (F i ∘ c) t,
        a • deriv (coord E q (F i ∘ c)) t,b • deriv (coord E q (F i ∘ d)) t))
        l (𝓝 (coord E q (f ∘ c) t,a • deriv (coord E q (f ∘ c)) t,
          b • deriv (coord E q (f ∘ d)) t)) := by
      rw [nhds_prod_eq,nhds_prod_eq]
      exact pairLimit hbase (pairLimit (ha.smul hdc) (hb.smul hdd))
    have htensor := (hB q (coord E q (f ∘ c) t)
      ((chartAt E q).map_source hq)).2.2
      (a • deriv (coord E q (f ∘ c)) t) (b • deriv (coord E q (f ∘ d)) t)
    have hlim : Tendsto (fun i => tensorValue B q (F i ∘ c) (F i ∘ d) t a b)
        l (𝓝 (tensorValue B q (f ∘ c) (f ∘ d) t a b)) :=
      htensor.tendsto.comp hargs
    have hsrc : ∀ᶠ i in l, F i (c t) ∈ (chartAt E q).source :=
      hpt (c t) ((chartAt E q).open_source.mem_nhds hq)
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [hF,hsrc] with i hi hs
    exact (hi.2.2 p q c d t hc hd he hs a b).symm

private def isometryPairs (B : M → E → E → E → ℝ) : Set ((M → M) × (M → M)) :=
  {p | Symmetry B p.1 ∧ Symmetry B p.2 ∧
    Function.LeftInverse p.2 p.1 ∧ Function.LeftInverse p.1 p.2}

private lemma closed_isometryPairs {B : M → E → E → E → ℝ}
    (hB : RegularMetric B) : IsClosed (isometryPairs B) := by
  apply isClosed_of_closure_subset
  intro p hp
  let l := 𝓝[isometryPairs B] p
  have hl : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have he : ∀ᶠ q in l, q ∈ isometryPairs B := self_mem_nhdsWithin
  have h₁ (x : M) : Tendsto (fun q : (M → M) × (M → M) => q.1 x)
      l (𝓝 (p.1 x)) := by
    have hc : Continuous (fun q : (M → M) × (M → M) => q.1 x) :=
      (continuous_apply x).comp continuous_fst
    exact hc.continuousAt.continuousWithinAt
  have h₂ (x : M) : Tendsto (fun q : (M → M) × (M → M) => q.2 x)
      l (𝓝 (p.2 x)) := by
    have hc : Continuous (fun q : (M → M) × (M → M) => q.2 x) :=
      (continuous_apply x).comp continuous_snd
    exact hc.continuousAt.continuousWithinAt
  obtain ⟨hf,jf⟩ := limitSymmetry hB
    (F := fun q : (M → M) × (M → M) => q.1) (f := p.1)
    (he.mono fun _ hq => hq.1) h₁
  obtain ⟨hg,jg⟩ := limitSymmetry hB
    (F := fun q : (M → M) × (M → M) => q.2) (f := p.2)
    (he.mono fun _ hq => hq.2.1) h₂
  refine ⟨hf,hg,?_,?_⟩
  · intro x
    have h : Tendsto (fun q : (M → M) × (M → M) => q.2 (q.1 x))
        l (𝓝 (p.2 (p.1 x))) := (jg (p.1 x)).comp (pairLimit tendsto_id (h₁ x))
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with q hq
    exact (hq.2.2.1 x).symm
  · intro x
    have h : Tendsto (fun q : (M → M) × (M → M) => q.1 (q.2 x))
        l (𝓝 (p.1 (p.2 x))) := (jf (p.2 x)).comp (pairLimit tendsto_id (h₂ x))
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with q hq
    exact (hq.2.2.2 x).symm

/-- Compactness of the full holomorphic isometry group. The pointwise
product is compact by Tychonoff. Joint evaluation on its closed subset
of inverse pairs supplies a continuous map into the compact-open space. -/
private lemma compact_holomorphic_isometries [CompactSpace M]
    {B : M → E → E → E → ℝ} (hB : RegularMetric B) :
    IsCompact {f : HolAut E M | PreservesTensor B f.1} := by
  let S := isometryPairs B
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp
    (closed_isometryPairs hB).isCompact
  let e := fun t : S × M => t.1.1.1 t.2
  have ce : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨p,x⟩
    have ev (y : M) : Continuous (fun q : S => q.1.1 y) :=
      (continuous_apply y).comp (continuous_fst.comp continuous_subtype_val)
    have hp : ∀ᶠ q in 𝓝 p, Symmetry B q.1.1 :=
      Eventually.of_forall fun q => q.2.1
    change Tendsto (fun t : S × M => t.1.1.1 t.2) (𝓝 (p,x)) (𝓝 (p.1.1 x))
    rw [nhds_prod_eq]
    exact (limitSymmetry hB (F := fun q : S => q.1.1) (f := p.1.1)
      hp (fun y => (ev y).continuousAt)).2 x
  let a : C(S × M,M) := ⟨e,ce⟩
  let j : S → HolAut E M := fun p =>
    ⟨a.curry p,p.2.1.2.1,(⟨p.1.2,p.2.2.1.1⟩ : C(M,M)),
      p.2.2.1.2.1,p.2.2.2.1,p.2.2.2.2⟩
  have cj : Continuous j := a.curry.continuous.subtype_mk _
  have hr : range j = {f : HolAut E M | PreservesTensor B f.1} := by
    apply Set.ext
    intro f
    constructor
    · rintro ⟨p,rfl⟩
      exact p.2.1.2.2
    · intro hf
      obtain ⟨g,hg,hl,hr⟩ := f.2.2
      have hi := inverse_preserves hg g.continuous hr hf
      let p : S := ⟨((f.1 : M → M),(g : M → M)),
        ⟨f.1.continuous,f.2.1,hf⟩,⟨g.continuous,hg,hi⟩,hl,hr⟩
      refine ⟨p,?_⟩
      apply Subtype.ext
      exact ContinuousMap.ext fun _ => rfl
  rw [← hr]
  exact isCompact_range cj

end Discs

/-- A closed embedding identifies the preimage of a compact set with
its intersection with the closed range. -/
private lemma compact_closed_preimage {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] {j : X → Z}
    (hj : Topology.IsClosedEmbedding j) {s : Set Z} (hs : IsCompact s) :
    IsCompact (j ⁻¹' s) := by
  have hi : Topology.IsInducing j := hj.1.1
  apply hi.isCompact_iff.mpr
  rw [image_preimage_eq_inter_range]
  exact hs.inter_right hj.isClosed_range

open NonlinearHodge.PaperGeometry

set_option synthInstance.maxHeartbeats 250000

universe u

/-- A real two-tensor on the tangent fibers in the project's model-space
representation. The Kähler conditions are imposed on its chart pullbacks. -/
abbrev RealPairing (Y : ComplexManifold.{u}) :=
  Y.carrier → Y.model → Y.model → ℝ

/-- The Hermitian tensor associated to ω, with the convention
ω(u,v) = g(iu,v). Its real part is g(u,v) = ω(-iu,v).
The project's Tensor constructor takes the evaluation function. -/
def hermitianFromForm (Y : ComplexManifold.{u}) (formY : RealPairing Y) :
    SuspendedMetric.Tensor Y where
  eval t := ⟨formY t.1 ((-Complex.I) • t.2.1) t.2.2,formY t.1 t.2.1 t.2.2⟩

/-- Evaluation recovers both the associated metric and the original form. -/
lemma hermitianFromForm_eval (Y : ComplexManifold.{u}) (formY : RealPairing Y)
    (y : Y.carrier) (u v : Y.model) :
    ((hermitianFromForm Y formY).eval (y,u,v)).re = formY y ((-Complex.I) • u) v ∧
    ((hermitianFromForm Y formY).eval (y,u,v)).im = formY y u v := by
  exact ⟨rfl,rfl⟩

/-- The metric coefficients obtained from the project's tensor pullback. -/
def realCoefficients (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y)
    (p : Y.carrier) (z a b : Y.model) : ℝ :=
  (SuspendedMetric.coefficient Y form (chartAt Y.model p).symm a b z).re

/-- The pullback of ω along an inverse holomorphic chart. -/
def formInChart (Y : ComplexManifold.{u}) (formY : RealPairing Y)
    (p : Y.carrier) (z a b : Y.model) : ℝ :=
  let φ : Y.model → Y.carrier := (chartAt Y.model p).symm
  let D : Y.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) φ z
  formY (φ z) (D a) (D b)

/-- Complex linearity of the chart differential identifies the fundamental
form of the constructed metric with the given form in every chart. -/
lemma fundamental_realCoefficients (Y : ComplexManifold.{u}) (formY : RealPairing Y) :
    fundamental (realCoefficients Y (hermitianFromForm Y formY)) = formInChart Y formY := by
  funext p z a b
  let φ : Y.model → Y.carrier := (chartAt Y.model p).symm
  let D : Y.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) φ z
  change formY (φ z) ((-Complex.I) • D (Complex.I • a)) (D b) =
    formY (φ z) (D a) (D b)
  rw [map_smul D Complex.I a,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

/-- The Kähler condition on the real form, expressed in holomorphic
charts through its associated real metric. -/
def IsKahlerForm (Y : ComplexManifold.{u}) (formY : RealPairing Y) : Prop :=
  KahlerCoefficients (realCoefficients Y (hermitianFromForm Y formY))

/-- Compactness of all biholomorphisms preserving the specified Kähler
form, before restriction to the identity component or to any subgroup. -/
lemma compactFormPreservers (Y : ComplexManifold.{u})
    [CompactSpace Y.carrier] [T2Space Y.carrier] [FiniteDimensional ℂ Y.model]
    (formY : RealPairing Y) (hform : IsKahlerForm Y formY) :
    IsCompact {f : HolAut Y.model Y.carrier | PreservesTensor (formInChart Y formY) f.1} := by
  let _ : ProperSpace Y.model := FiniteDimensional.proper ℂ Y.model
  let B := realCoefficients Y (hermitianFromForm Y formY)
  have hb : KahlerCoefficients B := hform
  have hfund : fundamental B = formInChart Y formY := fundamental_realCoefficients Y formY
  have he : {f : HolAut Y.model Y.carrier | PreservesTensor (formInChart Y formY) f.1} =
      {f : HolAut Y.model Y.carrier | PreservesTensor B f.1} := by
    rw [← hfund]
    exact Set.ext fun f => preserves_fundamental_iff B f.1
  rw [he]
  exact compact_holomorphic_isometries (regular_of_kahler hb)

/-- Global complex reductivity in the faithful algebraic presentation
of Li–Sheng Definition 5.20. The matrix group is Zariski closed with
trivial unipotent radical. The multiplicative equivalence identifies
all of its points with G, and the matrix and inverse matrix coordinates
are holomorphic for the given complex Lie structure on G. -/
def HasReductivePresentation (G : Type*) [Group G] [TopologicalSpace G]
    (L : Type*) [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace L G] : Prop :=
  ∃ (H : Definition520.ReductiveGroup) (e : G ≃* H.Points),
    Topology.IsEmbedding (fun g : G => H.coord (e g)) ∧
    ∀ i : Definition520.Slot H.n, MDifferentiable 𝓘(ℂ,L) 𝓘(ℂ,ℂ)
      (fun g : G => H.coord (e g) i)

/-- The given embedding with codomain restricted to the identity
component of the automorphism space. -/
def componentMap {G : Type*} [One G] {A : Type*} [TopologicalSpace A]
    (ρ : G → A) (h₀ : ∀ g, ρ g ∈ connectedComponent (ρ 1)) :
    G → ↥(connectedComponent (ρ 1)) := fun g => ⟨ρ g,h₀ g⟩

/-- Stabilizer of the original Kähler form under pullback. -/
def metricStabilizer (Y : ComplexManifold.{u}) (formY : RealPairing Y)
    {G : Type*} (ρ : G → HolAut Y.model Y.carrier) : Set G :=
  {g | PreservesTensor (formInChart Y formY) (ρ g).1}

/-- Restriction to the closed identity component and then to a closed
embedded subgroup. This topological step only needs the two embeddings. -/
private lemma compactRestriction {A : Type*} [TopologicalSpace A]
    {G : Type*} [One G] [TopologicalSpace G]
    (ρ : G → A) (h₀ : ∀ g, ρ g ∈ connectedComponent (ρ 1))
    (hclosed : Topology.IsClosedEmbedding (componentMap ρ h₀))
    {s : Set A} (hs : IsCompact s) :
    IsCompact (ρ ⁻¹' s) ∧ IsCompact (componentMap ρ h₀ '' (ρ ⁻¹' s)) := by
  let A₀ := connectedComponent (ρ 1)
  have hinc : Topology.IsClosedEmbedding (Subtype.val : A₀ → A) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · constructor
      rfl
    · intro a b h
      exact Subtype.ext h
    · have hr : range (Subtype.val : A₀ → A) = A₀ := by
        apply Set.ext
        intro f
        constructor
        · rintro ⟨a,rfl⟩
          exact a.2
        · intro hf
          exact ⟨⟨f,hf⟩,rfl⟩
      rw [hr]
      change IsClosed (connectedComponent (ρ 1))
      apply isClosed_connectedComponent
  have hc₀ := compact_closed_preimage hinc hs
  have hK : IsCompact (ρ ⁻¹' s) := compact_closed_preimage hclosed hc₀
  exact ⟨hK,hK.image hclosed.continuous⟩

/-- The compactness argument applies to every closed embedding into
the identity component. The algebraic and Lie group hypotheses of
Proposition 5.28 enter only in the subsequent specialization. -/
lemma compactStabilizerAndImageOfClosedEmbedding
    (Y : ComplexManifold.{u}) [CompactSpace Y.carrier] [T2Space Y.carrier]
    [FiniteDimensional ℂ Y.model]
    (formY : RealPairing Y) (hform : IsKahlerForm Y formY)
    {G : Type*} [One G] [TopologicalSpace G]
    (ρ : G → HolAut Y.model Y.carrier)
    (h₀ : ∀ g, ρ g ∈ connectedComponent (ρ 1))
    (hclosed : Topology.IsClosedEmbedding (componentMap ρ h₀)) :
    IsCompact (metricStabilizer Y formY ρ) ∧
      IsCompact (componentMap ρ h₀ '' metricStabilizer Y formY ρ) := by
  have hall := compactFormPreservers Y formY hform
  exact compactRestriction ρ h₀ hclosed hall

/-- Li–Sheng, Proposition 5.28, compactness step. The connected complex
reductive Lie group acts jointly holomorphically, with the specified
closed embedding into Aut₀(Y). The stabilizer and its image are compact.
The subsequent compact-real-form assertion is separate. -/
lemma compactStabilizerAndImageOfReductiveAction
    (Y : ComplexManifold.{u}) [CompactSpace Y.carrier] [T2Space Y.carrier]
    [FiniteDimensional ℂ Y.model]
    (formY : RealPairing Y) (hform : IsKahlerForm Y formY)
    {G : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]
    [ChartedSpace L G] [LieGroup 𝓘(ℂ,L) ∞ G]
    (_hred : HasReductivePresentation G L)
    (ρ : G → HolAut Y.model Y.carrier)
    (_hone : ∀ y : Y.carrier, (ρ 1).1 y = y)
    (_hmul : ∀ (g h : G) (y : Y.carrier),
      (ρ (g * h)).1 y = (ρ g).1 ((ρ h).1 y))
    (_hhol : MDifferentiable (𝓘(ℂ,L).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
      (fun p : G × Y.carrier => (ρ p.1).1 p.2))
    (h₀ : ∀ g, ρ g ∈ connectedComponent (ρ 1))
    (hclosed : Topology.IsClosedEmbedding (componentMap ρ h₀)) :
    IsCompact (metricStabilizer Y formY ρ) ∧
      IsCompact (componentMap ρ h₀ '' metricStabilizer Y formY ρ) := by
  exact compactStabilizerAndImageOfClosedEmbedding Y formY hform ρ h₀ hclosed

end NzLean.NonlinearHarmonicMetrics.CompactMetricStabilizer

end
