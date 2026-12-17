import ComplexFiberBundle.Geometry.Mabuchi.KahlerMetricRealization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-
Li–Sheng, arXiv:2602.13838v3, §5, proof of Lemma 5.26 near line 2205.
This is the joint continuity step in the compact pullback-pairs argument.
The diffeomorphism topology uses compact-open conditions on all coordinate
derivatives. For tensors we use the scalar coefficient probes of
KahlerMetricRealization. The spatial chain and product rules below give
joint continuity of all derivatives. The compact tube lemma then gives
continuity of the defining suprema.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization

namespace NzLean.NonlinearHarmonicMetrics.JointSmoothMetricPullback

universe u v w

section Neighborhoods

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

private lemma compose_at {Z : Type*} [TopologicalSpace Z]
    (p : P) (f : P → X) (g : X → Z)
    (hf : ContinuousAt f p) (hg : ContinuousAt g (f p)) :
    ContinuousAt (fun t => g (f t)) p :=
  (show Tendsto g (𝓝 (f p)) (𝓝 (g (f p))) from hg).comp
    (show Tendsto f (𝓝 p) (𝓝 (f p)) from hf)

private lemma ev_at {f : P → X} {p : P} (hf : ContinuousAt f p)
    {R : X → Prop} (h : ∀ᶠ x in 𝓝 (f p), R x) :
    ∀ᶠ q in 𝓝 p, R (f q) :=
  (show Tendsto f (𝓝 p) (𝓝 (f p)) from hf).eventually h

private lemma ev_mem {f : P → X} {p : P} (hf : ContinuousAt f p)
    {U : Set X} (h : U ∈ 𝓝 (f p)) : ∀ᶠ q in 𝓝 p, f q ∈ U :=
  ev_at hf (R := fun x => x ∈ U) h

private lemma near_fst {p : P} (x : X) {R : P → Prop}
    (h : ∀ᶠ q in 𝓝 p, R q) : ∀ᶠ t : P × X in 𝓝 (p,x), R t.1 :=
  (show Tendsto (@Prod.fst P X) (𝓝 (p,x)) (𝓝 p) from
    continuous_fst.continuousAt).eventually h

private lemma near_snd (p : P) {x : X} {R : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, R y) : ∀ᶠ t : P × X in 𝓝 (p,x), R t.2 :=
  (show Tendsto (@Prod.snd P X) (𝓝 (p,x)) (𝓝 x) from
    continuous_snd.continuousAt).eventually h

private lemma near_near {p : P} {R : P → Prop}
    (h : ∀ᶠ t in 𝓝 p, R t) :
    ∀ᶠ q in 𝓝 p, ∀ᶠ t in 𝓝 q, R t := by
  have hi : p ∈ interior {q | R q} := mem_interior_iff_mem_nhds.mpr h
  filter_upwards [isOpen_interior.mem_nhds hi] with q hq
  exact mem_interior_iff_mem_nhds.mp hq

private lemma near_slices {q : P × X} {R : P × X → Prop}
    (h : ∀ᶠ t in 𝓝 q, R t) :
    ∀ᶠ t in 𝓝 q, ∀ᶠ x in 𝓝 t.2, R (t.1,x) := by
  filter_upwards [near_near h] with t ht
  have hc : ContinuousAt (fun x : X => (t.1,x)) t.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ev_at hc (R := R) ht

private lemma cont_eq {f g : P → X} {p : P} (hf : ContinuousAt f p)
    (he : g =ᶠ[𝓝 p] f) : ContinuousAt g p := by
  change Tendsto g (𝓝 p) (𝓝 (g p))
  rw [he.eq_of_nhds]
  exact (show Tendsto f (𝓝 p) (𝓝 (f p)) from hf).congr' he.symm

/-- The finite-subcover step in the form of the compact tube lemma. -/
private lemma compact_all {p : P} {K : Set X} (hk : IsCompact K)
    (R : P → X → Prop)
    (h : ∀ x ∈ K, ∀ᶠ t : P × X in 𝓝 (p,x), R t.1 t.2) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K, R q x := by
  let W := {t : P × X | R t.1 t.2}
  have sub : ({p} : Set P) ×ˢ K ⊆ interior W := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    change q = p at hq
    subst q
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,h₁,h₂,h₃,h₄,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  have hu : IsOpen U := by assumption
  have hp : ({p} : Set P) ⊆ U := by assumption
  have hv : K ⊆ V := by assumption
  filter_upwards [hu.mem_nhds (hp (mem_singleton p))] with q hq
  intro x hx
  have hw : (q,x) ∈ W :=
    interior_subset (hUV (show (q,x) ∈ U ×ˢ V from ⟨hq,hv hx⟩))
  exact hw

private lemma continuous_compact_sup {K : Set X} (hk : IsCompact K)
    (f : P → X → ℝ)
    (hf : ∀ p : P, ∀ x ∈ K,
      ContinuousAt (fun t : P × X => f t.1 t.2) (p,x)) :
    Continuous (fun p => sSup (f p '' K)) := by
  by_cases hn : K.Nonempty
  case neg =>
    have he : K = ∅ := by
      ext x
      exact ⟨fun hx => False.elim (hn ⟨x,hx⟩), fun hx => False.elim hx⟩
    subst K
    simp only [Set.image_empty]
    exact continuous_const
  have slice (p : P) (x : X) (hx : x ∈ K) : ContinuousAt (f p) x :=
    compose_at x (fun y : X => (p,y)) (fun t : P × X => f t.1 t.2)
      (continuous_const.prodMk continuous_id).continuousAt (hf p x hx)
  have upper (q r : P) (δ : ℝ)
      (h : ∀ x ∈ K, dist (f q x) (f r x) < δ) :
      sSup (f q '' K) ≤ sSup (f r '' K) + δ := by
    have hc : ContinuousOn (f r) K :=
      fun x hx => (slice r x hx).continuousWithinAt
    have hb := (hk.image_of_continuousOn hc).bddAbove
    refine csSup_le (hn.image (f q)) ?_
    rintro _ ⟨x,hx,rfl⟩
    change f q x ≤ sSup (f r '' K) + δ
    have hle : f r x ≤ sSup (f r '' K) := le_csSup hb ⟨x,hx,rfl⟩
    have hd := h x hx
    rw [Real.dist_eq, abs_lt] at hd
    linarith only [hle, hd.2]
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, dist (f q x) (f p x) < ε / 2 := by
    refine compact_all hk (fun q x => dist (f q x) (f p x) < ε / 2) ?_
    intro x hx
    have hc : ContinuousAt
        (fun t : P × X => dist (f t.1 t.2) (f p t.2)) (p,x) :=
      (hf p x hx).dist (compose_at (p,x) Prod.snd (f p)
        continuous_snd.continuousAt (slice p x hx))
    exact ev_mem hc (Iio_mem_nhds (show dist (f p x) (f p x) < ε / 2 by
      rw [dist_self]
      exact half_pos hε))
  filter_upwards [he] with q hq
  have h₁ := upper q p (ε / 2) hq
  have h₂ := upper p q (ε / 2) (fun x hx => by
    rw [dist_comm]
    exact hq x hx)
  change dist (sSup (f q '' K)) (sSup (f p '' K)) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h₁,h₂,hε]

end Neighborhoods

section Iterates

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma smooth_comp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (x : D) (f : D → E) (g : E → V)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) :
    ContDiffAt ℝ ∞ (fun y => g (f y)) x :=
  hg.comp x hf

private lemma compact_neighborhood [FiniteDimensional ℝ E] {z : E} {S : Set E}
    (hs : S ∈ 𝓝 z) : ∃ K : Set E, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ S := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨Metric.closedBall z (r / 2), isCompact_closedBall _ _,
    Metric.closedBall_mem_nhds _ (half_pos hr),
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hb⟩

private lemma order_zero (f : E → V) (x : E) :
    iteratedFDeriv ℝ 0 f x =
      (continuousMultilinearCurryFin0 ℝ E V).symm (f x) := by
  rfl

/-- The currying equivalences preserve differences and hence distances.
We first prove these facts for an arbitrary real linear isometry equivalence. -/
private lemma iso_sub (T : E ≃ₗᵢ[ℝ] V) (x y : E) :
    T (x - y) = T x - T y :=
  map_sub T x y

private lemma iso_cont_at {P : Type*} [TopologicalSpace P]
    (T : E ≃ₗᵢ[ℝ] V) (f : P → E) (p : P) :
    ContinuousAt (fun t => T (f t)) p ↔ ContinuousAt f p := by
  have hd (x y : E) : dist (T x) (T y) = dist x y := by
    rw [dist_eq_norm_sub, ← iso_sub T x y, LinearIsometryEquiv.norm_map,
      dist_eq_norm_sub]
  simp only [ContinuousAt, Metric.tendsto_nhds, hd]

private lemma iter_zero_at {P : Type*} [TopologicalSpace P]
    (F : P → E → V) (z : P → E) (p : P) :
    ContinuousAt (fun t => iteratedFDeriv ℝ 0 (F t) (z t)) p ↔
    ContinuousAt (fun t => F t (z t)) p := by
  simp only [ContinuousAt, Metric.tendsto_nhds, order_zero, dist_eq_norm_sub,
    ← map_sub, LinearIsometryEquiv.norm_map]

private lemma iter_succ_at {P : Type*} [TopologicalSpace P]
    (F : P → E → V) (z : P → E) (p : P) (k : ℕ) :
    ContinuousAt (fun t => iteratedFDeriv ℝ (k+1) (F t) (z t)) p ↔
    ContinuousAt (fun t => iteratedFDeriv ℝ k (fderiv ℝ (F t)) (z t)) p := by
  have h := iso_cont_at (continuousMultilinearCurryRightEquiv' ℝ k E V).symm
    (fun t : P => iteratedFDeriv ℝ k (fderiv ℝ (F t)) (z t)) p
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact h

private lemma smooth_fderiv_at {f : E → V} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (by simp)

private lemma iter_same (k : ℕ) {f g : E → V} {x : E}
    (he : f =ᶠ[𝓝 x] g) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  induction k generalizing x with
  | zero => rw [order_zero, order_zero, he.eq_of_nhds]
  | succ k ih =>
    have hp : ∀ᶠ y in 𝓝 x, f y = g y := he
    have hh : iteratedFDeriv ℝ k f =ᶠ[𝓝 x] iteratedFDeriv ℝ k g := by
      filter_upwards [near_near hp] with t ht
      exact ih ht
    have hd : fderiv ℝ (iteratedFDeriv ℝ k f) x =
        fderiv ℝ (iteratedFDeriv ℝ k g) x := by
      apply Filter.EventuallyEq.fderiv_eq
      exact hh
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd]

private lemma smooth_derivative {f : E → V} {x : E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.mono fun _ hy => smooth_fderiv_at hy

private lemma iter_sub_step {f g : E → V} {x : E} {k : ℕ}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (ih : iteratedFDeriv ℝ k (fun t => fderiv ℝ f t - fderiv ℝ g t) x =
      iteratedFDeriv ℝ k (fderiv ℝ f) x - iteratedFDeriv ℝ k (fderiv ℝ g) x) :
    iteratedFDeriv ℝ (k+1) (fun t => f t - g t) x =
      iteratedFDeriv ℝ (k+1) f x - iteratedFDeriv ℝ (k+1) g x := by
  have he : fderiv ℝ (fun t => f t - g t) =ᶠ[𝓝 x]
      (fun t => fderiv ℝ f t - fderiv ℝ g t) := by
    filter_upwards [hf,hg] with y ha hb
    exact ((ha.differentiableAt (by simp)).hasFDerivAt.sub
      (hb.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hs := iso_sub (continuousMultilinearCurryRightEquiv' ℝ k E V).symm
    (iteratedFDeriv ℝ k (fderiv ℝ f) x)
    (iteratedFDeriv ℝ k (fderiv ℝ g) x)
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  rw [iter_same k he, ih] <;> exact hs

end Iterates

private lemma iter_cont {E : Type u} {V : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) {f : E → V} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (iteratedFDeriv ℝ k f) x := by
  have aux : ∀ (n : ℕ) {B : Type (max u v)} [NormedAddCommGroup B]
      [NormedSpace ℝ B] {a : E → B}, ContDiffAt ℝ ∞ a x →
      ContinuousAt (iteratedFDeriv ℝ n a) x := by
    intro n
    induction n with
    | zero =>
      intro B iB jB a ha
      exact (iter_zero_at (fun _ : E => a) id x).mpr ha.continuousAt
    | succ n ih =>
      intro B iB jB a ha
      exact (iter_succ_at (fun _ : E => a) id x n).mpr
        (ih (a := fderiv ℝ a) (smooth_fderiv_at ha))
  cases k with
  | zero => exact (iter_zero_at (fun _ : E => f) id x).mpr hf.continuousAt
  | succ k =>
    exact (iter_succ_at (fun _ : E => f) id x k).mpr
      (aux k (a := fderiv ℝ f) (smooth_fderiv_at hf))

private lemma iter_sub {E : Type u} {V : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) {f g : E → V} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    iteratedFDeriv ℝ k (fun t => f t - g t) x =
      iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k g x := by
  have aux : ∀ (n : ℕ) {B : Type (max u v)} [NormedAddCommGroup B]
      [NormedSpace ℝ B] {a b : E → B},
      (∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ a t) →
      (∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ b t) →
      iteratedFDeriv ℝ n (fun t => a t - b t) x =
        iteratedFDeriv ℝ n a x - iteratedFDeriv ℝ n b x := by
    intro n
    induction n with
    | zero =>
      intro B iB jB a b ha hb
      simp only [order_zero, map_sub]
    | succ n ih =>
      intro B iB jB a b ha hb
      exact iter_sub_step ha hb (ih (smooth_derivative ha) (smooth_derivative hb))
  cases k with
  | zero => simp only [order_zero, map_sub]
  | succ k =>
    exact iter_sub_step hf hg (aux k (smooth_derivative hf) (smooth_derivative hg))

section Families

variable {P E V W : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Spatial smoothness near a parameter-point pair and joint continuity
of all spatial derivatives through the specified order at that pair. -/
private structure Jets (n : ℕ) (f : P → E → V) (q : P × E) : Prop where
  regular : ∀ᶠ t in 𝓝 q, ContDiffAt ℝ ∞ (f t.1) t.2
  cont : ∀ k : ℕ, k ≤ n →
    ContinuousAt (fun t : P × E => iteratedFDeriv ℝ k (f t.1) t.2) q

private lemma zero_cont (f : P → E → V) (q : P × E) :
    ContinuousAt (fun t : P × E => iteratedFDeriv ℝ 0 (f t.1) t.2) q ↔
    ContinuousAt (fun t : P × E => f t.1 t.2) q :=
  iter_zero_at (fun t : P × E => f t.1) Prod.snd q

private lemma succ_cont (f : P → E → V) (q : P × E) (k : ℕ) :
    ContinuousAt (fun t : P × E => iteratedFDeriv ℝ (k+1) (f t.1) t.2) q ↔
    ContinuousAt (fun t : P × E =>
      iteratedFDeriv ℝ k (fderiv ℝ (f t.1)) t.2) q :=
  iter_succ_at (fun t : P × E => f t.1) Prod.snd q k

variable {n : ℕ} {q : P × E} {f g : P → E → V}

private lemma jets_zero
    (hs : ∀ᶠ t in 𝓝 q, ContDiffAt ℝ ∞ (f t.1) t.2)
    (hc : ContinuousAt (fun t : P × E => f t.1 t.2) q) : Jets 0 f q := by
  refine ⟨hs,?_⟩
  intro k hk
  have h : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  exact (zero_cont f q).mpr hc

private lemma jets_step
    (hs : ∀ᶠ t in 𝓝 q, ContDiffAt ℝ ∞ (f t.1) t.2)
    (hc : ContinuousAt (fun t : P × E => f t.1 t.2) q)
    (hd : Jets n (fun p => fderiv ℝ (f p)) q) : Jets (n+1) f q := by
  refine ⟨hs,?_⟩
  intro k hk
  cases k with
  | zero => exact (zero_cont f q).mpr hc
  | succ k => exact (succ_cont f q k).mpr (hd.cont k (Nat.le_of_succ_le_succ hk))

private lemma Jets.value (h : Jets n f q) :
    ContinuousAt (fun t : P × E => f t.1 t.2) q :=
  (zero_cont f q).mp (h.cont 0 (Nat.zero_le _))

private lemma Jets.lower (h : Jets (n+1) f q) : Jets n f q :=
  ⟨h.regular, fun k hk => h.cont k (Nat.le_succ_of_le hk)⟩

private lemma Jets.derivative (h : Jets (n+1) f q) :
    Jets n (fun p => fderiv ℝ (f p)) q := by
  refine ⟨h.regular.mono (fun _ ht => smooth_fderiv_at ht),?_⟩
  intro k hk
  exact (succ_cont f q k).mp (h.cont (k+1) (Nat.succ_le_succ hk))

private lemma Jets.congr (hf : Jets n f q)
    (he : ∀ᶠ t in 𝓝 q, g t.1 t.2 = f t.1 t.2) : Jets n g q := by
  have hh : ∀ᶠ t in 𝓝 q, g t.1 =ᶠ[𝓝 t.2] f t.1 := near_slices he
  refine ⟨?_,?_⟩
  · filter_upwards [hf.regular,hh] with t ht heq
    exact ht.congr_of_eventuallyEq heq
  · intro k hk
    refine cont_eq (hf.cont k hk) ?_
    filter_upwards [hh] with t ht
    exact iter_same k ht

private lemma Jets.sub (hf : Jets n f q) (hg : Jets n g q) :
    Jets n (fun p x => f p x - g p x) q := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.regular,hg.regular] with t ht hu
    exact ht.sub hu
  · intro k hk
    refine cont_eq ((hf.cont k hk).sub (hg.cont k hk)) ?_
    filter_upwards [near_slices hf.regular,near_slices hg.regular] with t ht hu
    exact iter_sub k (f := f t.1) (g := g t.1) ht hu

private lemma jets_constant (c : V) (n : ℕ) (q : P × E) :
    Jets n (fun _ _ => c) q := by
  refine ⟨Eventually.of_forall (fun _ => contDiffAt_const),?_⟩
  intro k _
  have h : ContDiffAt ℝ ∞ (fun _ : E => c) q.2 := contDiffAt_const
  exact compose_at q Prod.snd (iteratedFDeriv ℝ k (fun _ : E => c))
    continuous_snd.continuousAt (iter_cont k h)

private lemma Jets.add (hf : Jets n f q) (hg : Jets n g q) :
    Jets n (fun p x => f p x + g p x) q := by
  simpa only [zero_sub, sub_neg_eq_add] using
    hf.sub ((jets_constant (0 : V) n q).sub hg)

private lemma jets_sum {ι : Type*} [Fintype ι] (a : ι → P → E → V)
    (ha : ∀ i, Jets n (a i) q) : Jets n (fun p x => ∑ i, a i p x) q := by
  classical
  suffices h : ∀ s : Finset ι, Jets n (fun p x => ∑ i ∈ s, a i p x) q from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using jets_constant (0 : V) n q
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

private lemma jets_reparam {Q : Type*} [TopologicalSpace Q]
    {φ : Q → P} {r : Q} {x : E} (hφ : ContinuousAt φ r)
    (hf : Jets n f (φ r,x)) : Jets n (fun a => f (φ a)) (r,x) := by
  have hc : ContinuousAt (fun t : Q × E => (φ t.1,t.2)) (r,x) :=
    (compose_at (r,x) Prod.fst φ continuous_fst.continuousAt hφ).prodMk
      continuous_snd.continuousAt
  refine ⟨ev_at hc hf.regular,?_⟩
  intro k hk
  exact compose_at (r,x) (fun t : Q × E => (φ t.1,t.2))
    (fun t : P × E => iteratedFDeriv ℝ k (f t.1) t.2) hc (hf.cont k hk)

private lemma post_zero (T : V →L[ℝ] W) (hf : Jets 0 f q) :
    Jets 0 (fun p x => T (f p x)) q := by
  have ht : ContDiff ℝ ∞ T := T.contDiff
  refine jets_zero ?_ (compose_at q (fun t : P × E => f t.1 t.2)
    (fun v => T v) hf.value T.continuous.continuousAt)
  filter_upwards [hf.regular] with t h
  exact ht.contDiffAt.comp t.2 h

private lemma post_step (T : V →L[ℝ] W) (hf : Jets (n+1) f q)
    (ih : Jets n (fun p x => T.comp (fderiv ℝ (f p) x)) q) :
    Jets (n+1) (fun p x => T (f p x)) q := by
  have ht : ContDiff ℝ ∞ T := T.contDiff
  refine jets_step ?_ (compose_at q (fun t : P × E => f t.1 t.2)
    (fun v => T v) hf.value T.continuous.continuousAt) ?_
  · filter_upwards [hf.regular] with t h
    exact ht.contDiffAt.comp t.2 h
  · refine ih.congr ?_
    filter_upwards [hf.regular] with t h
    exact (T.hasFDerivAt.comp t.2 (h.differentiableAt (by simp)).hasFDerivAt).fderiv

end Families

private lemma Jets.post {P : Type*} [TopologicalSpace P]
    {E : Type u} {V : Type v} {W : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {f : P → E → V} {q : P × E}
    (hf : Jets n f q) (T : V →L[ℝ] W) :
    Jets n (fun p x => T (f p x)) q := by
  have aux : ∀ (k : ℕ) {B : Type (max u v)} {D : Type (max u w)}
      [NormedAddCommGroup B] [NormedSpace ℝ B]
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      (L : B →L[ℝ] D) {a : P → E → B},
      Jets k a q → Jets k (fun p x => L (a p x)) q := by
    intro k
    induction k with
    | zero =>
      intro B D iB jB iD jD L a ha
      exact post_zero L ha
    | succ k ih =>
      intro B D iB jB iD jD L a ha
      exact post_step L ha (ih ((ContinuousLinearMap.compL ℝ E B D) L) ha.derivative)
  cases n with
  | zero => exact post_zero T hf
  | succ n =>
    exact post_step T hf (aux n ((ContinuousLinearMap.compL ℝ E V W) T) hf.derivative)

section ChainRules

variable {P : Type*} [TopologicalSpace P]
  {E V W Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The two terms in the differential of a bilinear expression give the
induction on the order of jointly continuous derivatives. -/
private lemma jets_bilinear {n : ℕ} {q : P × E}
    (T : V →L[ℝ] W →L[ℝ] Z) {f : P → E → V} {g : P → E → W}
    (hf : Jets n f q) (hg : Jets n g q) :
    Jets n (fun p x => T (f p x) (g p x)) q := by
  induction n generalizing V W Z with
  | zero =>
    refine jets_zero ?_ ((hf.post T).value.clm_apply hg.value)
    filter_upwards [(hf.post T).regular,hg.regular] with t ht hu
    exact ht.clm_apply hu
  | succ n ih =>
    refine jets_step ?_ ((hf.post T).value.clm_apply hg.value) ?_
    · filter_upwards [(hf.post T).regular,hg.regular] with t ht hu
      exact ht.clm_apply hu
    · let T₁ := (ContinuousLinearMap.compL ℝ E W Z).comp T
      let T₂ := (ContinuousLinearMap.compL ℝ E V Z).comp T.flip
      have h₁ := ih T₁ hf.lower hg.derivative
      have h₂ := ih T₂ hg.lower hf.derivative
      refine (h₁.add h₂).congr ?_
      filter_upwards [hf.regular,hg.regular] with t ht hu
      have ha := (ht.differentiableAt (by simp)).hasFDerivAt
      have hb := (hu.differentiableAt (by simp)).hasFDerivAt
      refine ((T.hasFDerivAt.comp t.2 ha).clm_apply hb).fderiv.trans ?_
      apply ContinuousLinearMap.ext
      intro v
      rfl

private lemma jets_comp {n : ℕ} {q : P × E}
    {f : P → E → E} {g : P → E → V}
    (hf : Jets n f q) (hg : Jets n g (q.1,f q.1 q.2)) :
    Jets n (fun p x => g p (f p x)) q := by
  induction n generalizing V with
  | zero =>
    have hc : ContinuousAt (fun t : P × E => (t.1,f t.1 t.2)) q :=
      continuous_fst.continuousAt.prodMk hf.value
    refine jets_zero ?_ (compose_at q (fun t : P × E => (t.1,f t.1 t.2))
      (fun t : P × E => g t.1 t.2) hc hg.value)
    filter_upwards [hf.regular,ev_at hc hg.regular] with t ht hu
    exact smooth_comp t.2 (f t.1) (g t.1) ht hu
  | succ n ih =>
    have hc : ContinuousAt (fun t : P × E => (t.1,f t.1 t.2)) q :=
      continuous_fst.continuousAt.prodMk hf.value
    refine jets_step ?_ (compose_at q (fun t : P × E => (t.1,f t.1 t.2))
      (fun t : P × E => g t.1 t.2) hc hg.value) ?_
    · filter_upwards [hf.regular,ev_at hc hg.regular] with t ht hu
      exact smooth_comp t.2 (f t.1) (g t.1) ht hu
    · have h₁ := ih hf.lower hg.derivative
      refine (jets_bilinear (V := E →L[ℝ] V) (W := E →L[ℝ] E)
        (Z := E →L[ℝ] V) (ContinuousLinearMap.compL ℝ E E V)
        h₁ hf.derivative).congr ?_
      filter_upwards [hf.regular,ev_at hc hg.regular] with t ht hu
      exact ((hu.differentiableAt (by simp)).hasFDerivAt.comp t.2
        (ht.differentiableAt (by simp)).hasFDerivAt).fderiv

private def transport (T : Bil E) (D : E →L[ℝ] E) : Bil E :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip D).comp (T.comp D)

private lemma jets_transport {n : ℕ} {q : P × E}
    {T : P → E → Bil E} {D : P → E → E →L[ℝ] E}
    (ht : Jets n T q) (hd : Jets n D q) :
    Jets n (fun p x => transport (T p x) (D p x)) q := by
  let C : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have h₁ := Jets.post (W := (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) hd C
  have h₂ := jets_bilinear (V := Bil E) (W := E →L[ℝ] E) (Z := Bil E)
    (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) ht hd
  exact jets_bilinear (V := (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    (W := Bil E) (Z := Bil E)
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) h₁ h₂

end ChainRules

section Coefficients

variable {P E V : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def slot (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : E) : (E →L[ℝ] V) →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] V)).flip x

/-- Finite-dimensional reconstruction from evaluations at constant vectors.
Applying this twice recovers a bilinear field from its scalar coefficients. -/
private lemma jets_of_eval [FiniteDimensional ℝ E] {n : ℕ} {q : P × E}
    {f : P → E → E →L[ℝ] V}
    (h : ∀ u : E, Jets n (fun p x => f p x u) q) : Jets n f q := by
  let b := Module.finBasis ℝ E
  let L (i : Fin (Module.finrank ℝ E)) : V →L[ℝ] E →L[ℝ] V :=
    ((b.coord i).toContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ V)).flip
  have hs := jets_sum (q := q) (n := n)
    (fun i p x => L i (f p x (b i))) (fun i => (h (b i)).post (L i))
  refine hs.congr (Eventually.of_forall ?_)
  intro t
  apply ContinuousLinearMap.ext
  intro u
  change f t.1 t.2 u = slot V u (∑ i, L i (f t.1 t.2 (b i)))
  rw [map_sum]
  change f t.1 t.2 u = ∑ i, b.repr u i • f t.1 t.2 (b i)
  simpa only [map_sum, map_smul] using
    (congrArg (fun x => f t.1 t.2 x) (b.sum_repr u)).symm

end Coefficients

/-- The open domain of a fixed source-target coordinate expression. -/
def InCharts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    (f : Y → Y) (a b : Y) (z : E) : Prop :=
  z ∈ (chartAt E a).target ∧ f ((chartAt E a).symm z) ∈ (chartAt E b).source

def SmoothInCharts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (f : Y → Y) : Prop :=
  ∀ (a b : Y) (z : E), InCharts E f a b z →
    ContDiffAt ℝ ∞ (coordinates E f a b) z

/-- A smooth self-diffeomorphism, with smoothness of both maps expressed
in the same atlas used by the tensor fields. -/
structure SmoothDiffeomorphism (E Y : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] where
  homeo : Y ≃ₜ Y
  forward : SmoothInCharts E homeo
  backward : SmoothInCharts E homeo.symm

def coordinatePatch {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] (a b : Y) (k : ℕ) (K : Set E)
    (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E)) :
    Set (SmoothDiffeomorphism E Y) :=
  {d | ∀ z ∈ K, InCharts E d.homeo a b z ∧
    iteratedFDeriv ℝ k (coordinates E d.homeo a b) z ∈ U}

def diffeomorphismSubbasis (E Y : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] :
    Set (Set (SmoothDiffeomorphism E Y)) :=
  {S | ∃ (a b : Y) (k : ℕ) (K : Set E)
      (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E)),
    IsCompact K ∧ IsOpen U ∧ S = coordinatePatch a b k K U}

/-- The compact-open smooth topology, with the target chart retained on
the specified compact set throughout a basic neighborhood. -/
instance diffeomorphismTopology (E Y : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] :
    TopologicalSpace (SmoothDiffeomorphism E Y) :=
  TopologicalSpace.generateFrom (diffeomorphismSubbasis E Y)

abbrev Metrics (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] := ↥(RiemannianMetrics E Y)

section Coordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

private lemma in_charts_near {f : Y → Y} {a b : Y} {z : E}
    (hf : Continuous f) (h : InCharts E f a b z) :
    ∀ᶠ x in 𝓝 z, InCharts E f a b x := by
  have hc : ContinuousAt (fun x => f ((chartAt E a).symm x)) z :=
    compose_at z (fun x => (chartAt E a).symm x) f
      ((chartAt E a).symm.continuousAt h.1) hf.continuousAt
  have ht : ∀ᶠ x in 𝓝 z, x ∈ (chartAt E a).target :=
    (chartAt E a).open_target.mem_nhds h.1
  exact ht.and (ev_mem hc ((chartAt E b).open_source.mem_nhds h.2))

private lemma coord_target {f : Y → Y} {a b : Y} {z : E}
    (h : InCharts E f a b z) :
    coordinates E f a b z ∈ (chartAt E b).target :=
  (chartAt E b).map_source h.2

private lemma coord_inverse {f : Y → Y} {a b : Y} {z : E}
    (h : InCharts E f a b z) :
    (chartAt E b).symm (coordinates E f a b z) = f ((chartAt E a).symm z) :=
  (chartAt E b).left_inv h.2

private lemma identity_smooth (d : SmoothDiffeomorphism E Y) :
    SmoothInCharts E (id : Y → Y) := by
  intro a c z hz
  let b := d.homeo ((chartAt E a).symm z)
  have h : InCharts E d.homeo a b z := ⟨hz.1,mem_chart_source E b⟩
  have h' : InCharts E d.homeo.symm b c (coordinates E d.homeo a b z) := by
    refine ⟨coord_target h,?_⟩
    rw [coord_inverse h,d.homeo.symm_apply_apply]
    exact hz.2
  refine ((d.backward b c _ h').comp z (d.forward a b z h)).congr_of_eventuallyEq ?_
  filter_upwards [in_charts_near d.homeo.continuous h] with t ht
  change chartAt E c ((chartAt E a).symm t) =
    chartAt E c (d.homeo.symm ((chartAt E b).symm (coordinates E d.homeo a b t)))
  rw [coord_inverse ht,d.homeo.symm_apply_apply]

private lemma coordinate_chain {f g : Y → Y} {a b c : Y} {z : E}
    (hc : Continuous f) (hf : SmoothInCharts E f) (hg : SmoothInCharts E g)
    (h : InCharts E f a b z)
    (h' : g (f ((chartAt E a).symm z)) ∈ (chartAt E c).source) :
    fderiv ℝ (coordinates E (g ∘ f) a c) z =
      (fderiv ℝ (coordinates E g b c) (coordinates E f a b z)).comp
        (fderiv ℝ (coordinates E f a b) z) := by
  have hv : InCharts E g b c (coordinates E f a b z) := by
    refine ⟨coord_target h,?_⟩
    rw [coord_inverse h]
    exact h'
  have he : coordinates E (g ∘ f) a c =ᶠ[𝓝 z]
      (coordinates E g b c ∘ coordinates E f a b) := by
    filter_upwards [in_charts_near hc h] with x hx
    change chartAt E c (g (f ((chartAt E a).symm x))) =
      chartAt E c (g ((chartAt E b).symm (coordinates E f a b x)))
    rw [coord_inverse hx]
  have hd : fderiv ℝ (coordinates E (g ∘ f) a c) z =
      fderiv ℝ (coordinates E g b c ∘ coordinates E f a b) z := by
    apply Filter.EventuallyEq.fderiv_eq
    exact he
  rw [hd]
  exact (((hg b c _ hv).differentiableAt (by simp)).hasFDerivAt.comp z
    ((hf a b z h).differentiableAt (by simp)).hasFDerivAt).fderiv

private lemma differential_ne_zero (d : SmoothDiffeomorphism E Y) (y : Y)
    (v : E) (hv : v ≠ 0) :
    fderiv ℝ (coordinates E d.homeo y (d.homeo y)) (chartAt E y y) v ≠ 0 := by
  let z := chartAt E y y
  let b := d.homeo y
  have hy := mem_chart_source E y
  have hs : (chartAt E y).symm z = y := (chartAt E y).left_inv hy
  have ht : z ∈ (chartAt E y).target := (chartAt E y).map_source hy
  have h : InCharts E d.homeo y b z := by
    refine ⟨ht,?_⟩
    rw [hs]
    exact mem_chart_source E b
  have hg : d.homeo.symm (d.homeo ((chartAt E y).symm z)) ∈
      (chartAt E y).source := by
    rw [d.homeo.symm_apply_apply,hs]
    exact hy
  have H := coordinate_chain d.homeo.continuous d.forward d.backward h hg
  have ei : d.homeo.symm ∘ d.homeo = (id : Y → Y) := by
    funext t
    exact d.homeo.symm_apply_apply t
  have ee : coordinates E (id : Y → Y) y y =ᶠ[𝓝 z] (id : E → E) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds ht] with t htz
    exact (chartAt E y).right_inv htz
  have hi : fderiv ℝ (coordinates E (id : Y → Y) y y) z =
      ContinuousLinearMap.id ℝ E := by
    have hd : fderiv ℝ (coordinates E (id : Y → Y) y y) z =
        fderiv ℝ (id : E → E) z := by
      apply Filter.EventuallyEq.fderiv_eq
      exact ee
    rw [hd]
    exact (hasFDerivAt_id z).fderiv
  rw [ei,hi] at H
  intro hzero
  change fderiv ℝ (coordinates E d.homeo y b) z v = 0 at hzero
  have hh : v = (fderiv ℝ (coordinates E d.homeo.symm b y)
      (coordinates E d.homeo y b z)) (fderiv ℝ (coordinates E d.homeo y b) z v) :=
    congrArg (fun T : E →L[ℝ] E => T v) H
  rw [hzero,map_zero] at hh
  exact hv hh

private lemma pull_value (h : Y → Bil E) (f : Y → Y) (y : Y) (u v : E) :
    pullTwo h f y u v = h (f y)
      (fderiv ℝ (coordinates E f y (f y)) (chartAt E y y) u)
      (fderiv ℝ (coordinates E f y (f y)) (chartAt E y y) v) := by
  rfl

private lemma chart_value (h : Y → Bil E) (a : Y) (z u v : E) :
    twoChart h a z u v = h ((chartAt E a).symm z)
      (fderiv ℝ (coordinates E (id : Y → Y) a ((chartAt E a).symm z)) z u)
      (fderiv ℝ (coordinates E (id : Y → Y) a ((chartAt E a).symm z)) z v) := by
  rfl

/-- Coordinate form of the pullback. The two applications of the chain rule
cancel the preferred charts at the intermediate points. -/
private lemma chart_pull (d : SmoothDiffeomorphism E Y) (h : Y → Bil E)
    {a b : Y} {z : E} (hv : InCharts E d.homeo a b z) :
    twoChart (pullTwo h d.homeo) a z =
      transport (twoChart h b (coordinates E d.homeo a b z))
        (fderiv ℝ (coordinates E d.homeo a b) z) := by
  let y := (chartAt E a).symm z
  let L := fderiv ℝ (coordinates E d.homeo y (d.homeo y)) (chartAt E y y)
  let A₀ := fderiv ℝ (coordinates E (id : Y → Y) a y) z
  let D := fderiv ℝ (coordinates E d.homeo a b) z
  let B₀ := fderiv ℝ (coordinates E (id : Y → Y) b (d.homeo y))
    (coordinates E d.homeo a b z)
  have h₀ : InCharts E (id : Y → Y) a y z := ⟨hv.1,mem_chart_source E y⟩
  have hx : d.homeo ((chartAt E a).symm z) ∈ (chartAt E (d.homeo y)).source :=
    mem_chart_source E (d.homeo y)
  have h₁ : fderiv ℝ (coordinates E d.homeo a (d.homeo y)) z = L.comp A₀ :=
    coordinate_chain continuous_id (identity_smooth d) d.forward h₀ hx
  have h₂ : fderiv ℝ (coordinates E d.homeo a (d.homeo y)) z = B₀.comp D :=
    coordinate_chain d.homeo.continuous d.forward (identity_smooth d) hv hx
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [chart_value,pull_value]
  change h (d.homeo y) ((L.comp A₀) u) ((L.comp A₀) v) =
    twoChart h b (coordinates E d.homeo a b z) (D u) (D v)
  rw [← h₁,h₂,chart_value,coord_inverse hv]
  rfl

end Coordinates

section DiffeomorphismJets

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]

private lemma patch_near {d : SmoothDiffeomorphism E Y} {a b : Y} {z : E}
    (hv : InCharts E d.homeo a b z) (k : ℕ)
    (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E))
    (hu : IsOpen U) (hm : iteratedFDeriv ℝ k (coordinates E d.homeo a b) z ∈ U) :
    ∀ᶠ t : SmoothDiffeomorphism E Y × E in 𝓝 (d,z),
      InCharts E t.1.homeo a b t.2 ∧
        iteratedFDeriv ℝ k (coordinates E t.1.homeo a b) t.2 ∈ U := by
  let S := {x : E | InCharts E d.homeo a b x ∧
    iteratedFDeriv ℝ k (coordinates E d.homeo a b) x ∈ U}
  have hs : S ∈ 𝓝 z :=
    (in_charts_near d.homeo.continuous hv).and
      (ev_mem (iter_cont k (d.forward a b z hv)) (hu.mem_nhds hm))
  obtain ⟨K,hk,hn,hsub⟩ := compact_neighborhood hs
  have ho : IsOpen (coordinatePatch a b k K U) :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      (show coordinatePatch a b k K U ∈ diffeomorphismSubbasis E Y from
        ⟨a,b,k,K,U,hk,hu,rfl⟩)
  have hd : d ∈ coordinatePatch a b k K U := fun x hx => hsub hx
  have hp : ∀ᶠ f in 𝓝 d, f ∈ coordinatePatch a b k K U := ho.mem_nhds hd
  have hq : ∀ᶠ x in 𝓝 z, x ∈ K := hn
  filter_upwards [near_fst z hp,near_snd d hq] with t ht hx
  exact ht t.2 hx

private lemma joint_in_charts {d : SmoothDiffeomorphism E Y} {a b : Y} {z : E}
    (hv : InCharts E d.homeo a b z) :
    ∀ᶠ t : SmoothDiffeomorphism E Y × E in 𝓝 (d,z),
      InCharts E t.1.homeo a b t.2 :=
  (patch_near hv 0 Set.univ isOpen_univ (mem_univ _)).mono fun _ ht => ht.1

private lemma diffeo_jets {d : SmoothDiffeomorphism E Y} {a b : Y} {z : E}
    (hv : InCharts E d.homeo a b z) (n : ℕ) :
    Jets n (fun f : SmoothDiffeomorphism E Y => coordinates E f.homeo a b) (d,z) := by
  refine ⟨(joint_in_charts hv).mono (fun t ht => t.1.forward a b t.2 ht),?_⟩
  intro k _
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let y := iteratedFDeriv ℝ k (coordinates E d.homeo a b) z
  filter_upwards [patch_near hv k (Metric.ball y ε) Metric.isOpen_ball
    (Metric.mem_ball_self hε)] with t ht
  exact ht.2

end DiffeomorphismJets

section MetricJets

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

private lemma coefficient_smooth (h : Metrics E Y) (a : Y) (u v : E)
    {z : E} (hz : z ∈ (chartAt E a).target) :
    ContDiffAt ℝ ∞ (coefficient h.val a u v) z := by
  have hs : ContDiffAt ℝ ∞ (fun x => twoChart h.val a x u v) z :=
    ((h.property.2.2 a z hz).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E a).open_target.mem_nhds hz] with t ht
  simp only [coefficient,ite_eq_left ht]

private lemma probe_formula (h : Metrics E Y) (p : Probe E Y) {z : E}
    (hz : z ∈ (chartAt E p.a).target) :
    ‖iteratedFDeriv ℝ p.n
      (fun x => coefficient h.val p.a p.u p.v x - p.center x) z‖ =
      dist (iteratedFDeriv ℝ p.n (coefficient h.val p.a p.u p.v) z)
        (iteratedFDeriv ℝ p.n p.center z) := by
  have hn : ∀ᶠ x in 𝓝 z, x ∈ (chartAt E p.a).target :=
    (chartAt E p.a).open_target.mem_nhds hz
  have hf := hn.mono (fun _ hx => coefficient_smooth h p.a p.u p.v hx)
  have hg := hn.mono (fun x hx => p.smooth x hx)
  rw [iter_sub p.n hf hg,dist_eq_norm_sub]

private lemma probe_bound (h : Metrics E Y) (p : Probe E Y) {z : E}
    (hz : z ∈ p.K) :
    dist (iteratedFDeriv ℝ p.n (coefficient h.val p.a p.u p.v) z)
      (iteratedFDeriv ℝ p.n p.center z) ≤ probeValue h.val p := by
  let f := fun x => coefficient h.val p.a p.u p.v x - p.center x
  have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ p.n f x‖) p.K := by
    intro x hx
    have hs : ContDiffAt ℝ ∞ f x :=
      (coefficient_smooth h p.a p.u p.v (p.inside hx)).sub (p.smooth x (p.inside hx))
    exact (iter_cont p.n hs).norm.continuousWithinAt
  rw [← probe_formula h p (p.inside hz)]
  exact le_csSup (p.compact.image_of_continuousOn hc).bddAbove ⟨z,hz,rfl⟩

private lemma probe_zero (h : Metrics E Y) (p : Probe E Y) {z : E}
    (hz : z ∈ p.K) (he : coefficient h.val p.a p.u p.v = p.center) :
    probeValue h.val p = 0 := by
  apply le_antisymm
  · unfold probeValue
    refine csSup_le ⟨_,z,hz,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    change ‖iteratedFDeriv ℝ p.n
      (fun y => coefficient h.val p.a p.u p.v y - p.center y) x‖ ≤ 0
    apply le_of_eq
    rw [probe_formula h p (p.inside hx),he,dist_self]
  · exact le_trans dist_nonneg (probe_bound h p hz)

private lemma continuous_probe (p : Probe E Y) :
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    Continuous (fun h : Metrics E Y => probeValue h.val p) := by
  letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
  have hc : Continuous (fun h : Metrics E Y => probeValue h.val) :=
    continuous_induced_dom
  exact (continuous_apply p).comp hc

variable [FiniteDimensional ℝ E]

/-- A translated probe centered at the reference coefficient controls the
varying coefficient uniformly on a compact coordinate neighborhood. -/
private lemma coefficient_jets (h : Metrics E Y) (a : Y) (u v : E) {z : E}
    (hz : z ∈ (chartAt E a).target) (n : ℕ) :
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    Jets n (fun g : Metrics E Y => coefficient g.val a u v) (h,z) := by
  letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
  have ht : ∀ᶠ x in 𝓝 z, x ∈ (chartAt E a).target :=
    (chartAt E a).open_target.mem_nhds hz
  refine ⟨(near_snd h ht).mono (fun t hx => coefficient_smooth t.1 a u v hx),?_⟩
  intro k _
  obtain ⟨K,hk,hn,hsub⟩ := compact_neighborhood ((chartAt E a).open_target.mem_nhds hz)
  let p : Probe E Y :=
    { a := a
      n := k
      K := K
      compact := hk
      inside := hsub
      center := coefficient h.val a u v
      smooth := fun _ hx => coefficient_smooth h a u v hx
      u := u
      v := v }
  have hzK : z ∈ p.K := mem_of_mem_nhds hn
  have hzero : probeValue h.val p = 0 := probe_zero h p hzK rfl
  have hp : ContinuousAt (fun g : Metrics E Y => probeValue g.val p) h :=
    (continuous_probe p).continuousAt
  have hc : ContinuousAt (iteratedFDeriv ℝ p.n p.center) z :=
    iter_cont p.n (p.smooth z (p.inside hzK))
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h₁ : ∀ᶠ g in 𝓝 h, probeValue g.val p < ε / 2 :=
    ev_mem hp (Iio_mem_nhds (show probeValue h.val p < ε / 2 by
      rw [hzero]
      exact half_pos hε))
  have h₂ := (Metric.tendsto_nhds.mp hc) (ε / 2) (half_pos hε)
  have h₃ : ∀ᶠ x in 𝓝 z, x ∈ p.K := hn
  filter_upwards [near_fst z h₁,near_snd h h₂,near_snd h h₃] with t ha hb hx
  have hle := probe_bound t.1 p hx
  exact lt_of_le_of_lt (dist_triangle _ (iteratedFDeriv ℝ p.n p.center t.2) _)
    (lt_of_lt_of_eq (add_lt_add (lt_of_le_of_lt hle ha) hb) (add_halves ε))

private lemma metric_jets (h : Metrics E Y) (a : Y) {z : E}
    (hz : z ∈ (chartAt E a).target) (n : ℕ) :
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    Jets n (fun g : Metrics E Y => twoChart g.val a) (h,z) := by
  letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
  apply jets_of_eval
  intro u
  apply jets_of_eval
  intro v
  refine (coefficient_jets h a u v hz n).congr ?_
  have ht : ∀ᶠ x in 𝓝 z, x ∈ (chartAt E a).target :=
    (chartAt E a).open_target.mem_nhds hz
  filter_upwards [near_snd h ht] with t hx
  simp only [coefficient,ite_eq_left hx]

end MetricJets

section Pullback

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

private def raw_pull (p : SmoothDiffeomorphism E Y × Metrics E Y) : Y → Bil E :=
  pullTwo p.2.val p.1.homeo

variable [FiniteDimensional ℝ E]

/-- Order n of the pulled-back tensor uses order n of the metric and
order n+1 of the coordinate expression of the diffeomorphism. -/
private lemma raw_jets (p : SmoothDiffeomorphism E Y × Metrics E Y)
    (a : Y) {z : E} (hz : z ∈ (chartAt E a).target) (n : ℕ) :
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    Jets n (fun q : SmoothDiffeomorphism E Y × Metrics E Y =>
      twoChart (raw_pull q) a) (p,z) := by
  letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
  let b := p.1.homeo ((chartAt E a).symm z)
  have hv : InCharts E p.1.homeo a b z := ⟨hz,mem_chart_source E b⟩
  let F := fun q : SmoothDiffeomorphism E Y × Metrics E Y =>
    coordinates E q.1.homeo a b
  have hf : Jets (n+1) F (p,z) :=
    jets_reparam (φ := Prod.fst) (r := p) (x := z)
      continuous_fst.continuousAt (diffeo_jets hv (n+1))
  have hg : Jets n (fun q : SmoothDiffeomorphism E Y × Metrics E Y =>
      twoChart q.2.val b) (p,F p z) :=
    jets_reparam (φ := Prod.snd) (r := p) (x := F p z)
      continuous_snd.continuousAt (metric_jets p.2 b (coord_target hv) n)
  have hc : ContinuousAt
      (fun t : (SmoothDiffeomorphism E Y × Metrics E Y) × E => (t.1.1,t.2)) (p,z) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
  refine (jets_transport (jets_comp hf.lower hg) hf.derivative).congr ?_
  filter_upwards [ev_at hc (joint_in_charts hv)] with t ht
  exact chart_pull t.1.1 t.1.2.val ht

/-- Pullback preserves symmetry and positive definiteness. Smoothness follows
from the local coordinate computation used for continuity. -/
def metricPullback (p : SmoothDiffeomorphism E Y × Metrics E Y) : Metrics E Y := by
  refine ⟨raw_pull p,?_,?_,?_⟩
  · intro y u v
    simp only [raw_pull,pull_value]
    exact p.2.property.1 _ _ _
  · intro y v hv
    simp only [raw_pull,pull_value]
    exact p.2.property.2.1 _ _ (differential_ne_zero p.1 y v hv)
  · intro a z hz
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    have h := (raw_jets p a hz 0).regular
    exact h.self_of_nhds

private lemma pullback_probe (p : Probe E Y) :
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    Continuous (fun q : SmoothDiffeomorphism E Y × Metrics E Y =>
      probeValue (metricPullback q).val p) := by
  letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
  let F := fun q : SmoothDiffeomorphism E Y × Metrics E Y =>
    coefficient (metricPullback q).val p.a p.u p.v
  refine continuous_compact_sup p.compact
    (fun q x => ‖iteratedFDeriv ℝ p.n (fun z => F q z - p.center z) x‖) ?_
  intro q x hx
  have ht : ∀ᶠ z in 𝓝 x, z ∈ (chartAt E p.a).target :=
    (chartAt E p.a).open_target.mem_nhds (p.inside hx)
  have hj : Jets p.n F (q,x) := by
    have hr := raw_jets q p.a (p.inside hx) p.n
    refine ((hr.post (slot (E →L[ℝ] ℝ) p.u)).post (slot ℝ p.v)).congr ?_
    filter_upwards [near_snd q ht] with t htz
    simp only [F,coefficient,ite_eq_left htz] <;> rfl
  have hc := hj.cont p.n le_rfl
  have hd : ContinuousAt
      (fun t : (SmoothDiffeomorphism E Y × Metrics E Y) × E =>
        iteratedFDeriv ℝ p.n p.center t.2) (q,x) :=
    compose_at (q,x) Prod.snd (iteratedFDeriv ℝ p.n p.center)
      continuous_snd.continuousAt (iter_cont p.n (p.smooth x (p.inside hx)))
  refine cont_eq (hc.dist hd) ?_
  filter_upwards [near_snd q ht] with t htz
  exact probe_formula (metricPullback t.1) p htz

/-- Joint continuity on the entire space of smooth Riemannian metrics. -/
theorem continuous_metricPullback :
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    Continuous (metricPullback (E := E) (Y := Y)) := by
  letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
  apply continuous_induced_rng.mpr
  exact continuous_pi fun p => pullback_probe p

end Pullback

section ParameterDerivatives

variable {A : Type*} {E V : Type u}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint smoothness in a parameter chart implies continuity of every
iterated derivative in the spatial variable. -/
private lemma partial_jets (F : A → E → V) (q : A × E) (n : ℕ)
    (h : ContDiffAt ℝ ∞ (fun t : A × E => F t.1 t.2) q) :
    ContinuousAt (fun t : A × E => iteratedFDeriv ℝ n (F t.1) t.2) q := by
  induction n generalizing V with
  | zero => exact (zero_cont F q).mpr h.continuousAt
  | succ n ih =>
    refine (succ_cont F q n).mpr ?_
    apply ih (fun a => fderiv ℝ (F a))
    have hp : ContDiffAt ℝ ∞
        (fun t : (A × E) × E => (t.1.1,t.2)) (q,q.2) :=
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    have hh : ContDiffAt ℝ ∞
        (Function.uncurry (fun t : A × E => F t.1)) (q,q.2) := by
      exact smooth_comp (q,q.2)
        (fun t : (A × E) × E => (t.1.1,t.2))
        (fun t : A × E => F t.1 t.2) hp h
    have hs : ContDiffAt ℝ ∞ (@Prod.snd A E) q := contDiff_snd.contDiffAt
    exact hh.fderiv hs (by simp)

end ParameterDerivatives

section Action

variable {E Y L A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [NormedSpace ℂ E]
  [Group L] [MulAction L Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
  [TopologicalSpace L] [ChartedSpace A L]

private lemma action_cont (act : HolomorphicAction A E L Y) (l : L) :
    Continuous (fun y : Y => l • y) :=
  (holomorphicAction_iff_charts.mp act).1.comp (continuous_const.prodMk continuous_id)

private lemma action_smooth (act : HolomorphicAction A E L Y) (l : L) :
    SmoothInCharts E (fun y : Y => l • y) := by
  intro a b z hv
  have hi := (chartAt A l).left_inv (mem_chart_source A l)
  have hs : (chartAt A l).symm (chartAt A l l) • (chartAt E a).symm z ∈
      (chartAt E b).source := by
    rw [hi]
    exact hv.2
  have ha := (holomorphicAction_iff_charts (A := A) (E := E)
    (L := L) (Y := Y)).mp act
  have h := (ha.2 l a b (chartAt A l l) z
    ((chartAt A l).map_source (mem_chart_source A l)) hv.1 hs).1
  have hp : ContDiffAt ℝ ∞ (fun x : E => (chartAt A l l,x)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have hh : ContDiffAt ℝ ∞ (coordinates E
      (fun y : Y => (chartAt A l).symm (chartAt A l l) • y) a b) z :=
    smooth_comp z (fun x : E => (chartAt A l l,x))
      (fun t : A × E => coordinates E
        (fun y : Y => (chartAt A l).symm t.1 • y) a b t.2) hp h
  rw [hi] at hh
  exact hh

private def actionDiffeomorphism (act : HolomorphicAction A E L Y) (l : L) :
    SmoothDiffeomorphism E Y where
  homeo :=
    { toFun := fun y => l • y
      invFun := fun y => l⁻¹ • y
      left_inv := fun y => inv_smul_smul l y
      right_inv := fun y => smul_inv_smul l y
      continuous_toFun := action_cont act l
      continuous_invFun := action_cont act l⁻¹ }
  forward := action_smooth act l
  backward := action_smooth act l⁻¹

private lemma action_jet (act : HolomorphicAction A E L Y) {l : L}
    {a b : Y} {z : E} (hv : InCharts E (fun y : Y => l • y) a b z) (k : ℕ) :
    ContinuousAt (fun t : L × E =>
      iteratedFDeriv ℝ k (coordinates E (fun y : Y => t.1 • y) a b) t.2) (l,z) := by
  let F := fun s : A => coordinates E (fun y : Y => (chartAt A l).symm s • y) a b
  have hi := (chartAt A l).left_inv (mem_chart_source A l)
  have hs : (chartAt A l).symm (chartAt A l l) • (chartAt E a).symm z ∈
      (chartAt E b).source := by
    rw [hi]
    exact hv.2
  have ha := (holomorphicAction_iff_charts (A := A) (E := E)
    (L := L) (Y := Y)).mp act
  have h : ContDiffAt ℝ ∞ (fun t : A × E => F t.1 t.2) (chartAt A l l,z) :=
    (ha.2 l a b (chartAt A l l) z
      ((chartAt A l).map_source (mem_chart_source A l)) hv.1 hs).1
  have hc₁ : ContinuousAt (fun t : L × E => chartAt A l t.1) (l,z) :=
    compose_at (l,z) Prod.fst (fun g : L => chartAt A l g)
      continuous_fst.continuousAt ((chartAt A l).continuousAt (mem_chart_source A l))
  have hc : ContinuousAt (fun t : L × E => (chartAt A l t.1,t.2)) (l,z) :=
    hc₁.prodMk continuous_snd.continuousAt
  refine cont_eq (compose_at (l,z) (fun t : L × E => (chartAt A l t.1,t.2))
    (fun t : A × E => iteratedFDeriv ℝ k (F t.1) t.2) hc
    (partial_jets F (chartAt A l l,z) k h)) ?_
  have hn : ∀ᶠ g in 𝓝 l, g ∈ (chartAt A l).source :=
    (chartAt A l).open_source.mem_nhds (mem_chart_source A l)
  filter_upwards [near_fst z hn] with t ht
  change iteratedFDeriv ℝ k (coordinates E (fun y : Y => t.1 • y) a b) t.2 =
    iteratedFDeriv ℝ k (coordinates E
      (fun y : Y => (chartAt A l).symm (chartAt A l t.1) • y) a b) t.2
  rw [(chartAt A l).left_inv ht]

private lemma action_diffeomorphism_continuous (act : HolomorphicAction A E L Y) :
    Continuous (actionDiffeomorphism act) := by
  change @Continuous L (SmoothDiffeomorphism E Y) _
    (TopologicalSpace.generateFrom (diffeomorphismSubbasis E Y))
    (actionDiffeomorphism act)
  apply continuous_generateFrom_iff.mpr
  rintro S ⟨a,b,k,K,U,hk,hu,rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro l hl
  change ∀ᶠ g in 𝓝 l, ∀ z ∈ K, InCharts E (fun y : Y => g • y) a b z ∧
    iteratedFDeriv ℝ k (coordinates E (fun y : Y => g • y) a b) z ∈ U
  refine compact_all hk _ ?_
  intro z hz
  have h₀ : InCharts E (fun y : Y => l • y) a b z ∧
      iteratedFDeriv ℝ k (coordinates E (fun y : Y => l • y) a b) z ∈ U :=
    hl z hz
  have ha := (holomorphicAction_iff_charts (A := A) (E := E)
    (L := L) (Y := Y)).mp act
  have hx : ContinuousAt (fun t : L × E => (chartAt E a).symm t.2) (l,z) :=
    compose_at (l,z) Prod.snd (fun x : E => (chartAt E a).symm x)
      continuous_snd.continuousAt ((chartAt E a).symm.continuousAt h₀.1.1)
  have hc : ContinuousAt
      (fun t : L × E => t.1 • (chartAt E a).symm t.2) (l,z) :=
    compose_at (l,z) (fun t : L × E => (t.1,(chartAt E a).symm t.2))
      (fun t : L × Y => t.1 • t.2)
      (continuous_fst.continuousAt.prodMk hx) ha.1.continuousAt
  have ht : ∀ᶠ x in 𝓝 z, x ∈ (chartAt E a).target :=
    (chartAt E a).open_target.mem_nhds h₀.1.1
  exact ((near_snd l ht).and
    (ev_mem hc ((chartAt E b).open_source.mem_nhds h₀.1.2))).and
      (ev_mem (action_jet act h₀.1 k) (hu.mem_nhds h₀.2))

end Action

section Conclusion

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {L : Type*} [Group L] [MulAction L Y]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ E]
  [TopologicalSpace L] [ChartedSpace A L] [T2Space L]
  [SecondCountableTopology L] [ConnectedSpace L]
  [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
  [LieGroup (modelWithCornersSelf ℂ A) ∞ L]
  [IsManifold (modelWithCornersSelf ℂ E) 1 Y] [FaithfulSMul L Y]

/-- Joint continuity of metric pullback and of the pullback-pair map on
the fixed Kähler class. The embedding theorem supplies the continuous
inverse on the realized image and identifies the two pullback operations. -/
theorem jointContinuity (act : HolomorphicAction A E L Y) (G : Subgroup L)
    (w0 : Y → Bil E) (hw : IsKahler w0) :
    letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
    letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
    Continuous (metricPullback (E := E) (Y := Y)) ∧
      Continuous (fun p : ↥G × ↥(H0 w0) =>
        (p.2,pullRepresentative act w0 hw (p.1 : L) p.2)) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : TopologicalSpace (Metrics E Y) := smoothTopology (RiemannianMetrics E Y)
  letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
  have hm : Continuous (metricPullback (E := E) (Y := Y)) :=
    continuous_metricPullback
  obtain ⟨R,hR,heq⟩ : ∃ R : ↥(H0 w0) → Metrics E Y,
      Topology.IsEmbedding R ∧
      ∀ (g : ↥G) (w : ↥(H0 w0)),
        (R (pullRepresentative act w0 hw (g : L) w)).val =
          pullTwo (R w).val (fun y : Y => (g : L) • y) := by
    have h := smoothEquivariantEmbedding act G w0 hw
    exact ⟨_,h.1,fun g w => (h.2.2 g w).2⟩
  have ha : Continuous (fun p : ↥G × ↥(H0 w0) =>
      actionDiffeomorphism act (p.1 : L)) :=
    (action_diffeomorphism_continuous act).comp
      (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous (fun p : ↥G × ↥(H0 w0) =>
      metricPullback (actionDiffeomorphism act (p.1 : L),R p.2)) :=
    hm.comp (ha.prodMk (hR.continuous.comp continuous_snd))
  let B := fun p : ↥G × ↥(H0 w0) => pullRepresentative act w0 hw (p.1 : L) p.2
  have e : R ∘ B = (fun p : ↥G × ↥(H0 w0) =>
      metricPullback (actionDiffeomorphism act (p.1 : L),R p.2)) := by
    funext p
    apply Subtype.ext
    exact heq p.1 p.2
  have hr : Continuous (R ∘ B) := by
    rw [e]
    exact hc
  have hb : Continuous B := hR.isInducing.continuous_iff.mpr hr
  exact ⟨hm,continuous_snd.prodMk hb⟩

end Conclusion

end NzLean.NonlinearHarmonicMetrics.JointSmoothMetricPullback

end