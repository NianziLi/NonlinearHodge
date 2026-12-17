import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCoveringHom
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Subgroup.Center

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, proof of Lemma 3.23,
line 1455. This module proves the connected-center step of the universal
covering argument.

In identity coordinates the bracket is the differential of the adjoint
action, which is itself the differential of conjugation. We construct
central curves using local constant-rank coordinates for the adjoint
action. These coordinates give an embedded chart of the connected
center and compute its inclusion differential. Lifting the chart through
the covering homomorphism computes the second differential.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace NzLean.HolomorphicConnections

set_option maxHeartbeats 2700000

universe u v w

namespace CentralCoordinates

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem propagate {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P : X → Prop} (a : X) (ha : P a)
    (h : ∀ x : X, ∀ᶠ y in 𝓝 x, P y ↔ P x) : ∀ x, P x := by
  let S := {x | P x}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    (h x).mono fun _ hy => hy.mpr hx
  have hc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (h x).mono fun _ hy => fun hp => hx (hy.mp hp)
  intro x
  by_contra hx
  have H := isPreconnected_univ S Sᶜ ho hc (by simp)
    ⟨a, mem_univ _, ha⟩ ⟨x, mem_univ _, hx⟩
  simpa [Set.inter_assoc] using H

private theorem constantNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {a : E}
    (h : ∀ᶠ x in 𝓝 a, HasFDerivAt f (0 : E →L[ℂ] F) x) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  letI := NormedSpace.restrictScalars ℝ ℂ F
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  have hd : ∀ x ∈ Metric.ball a r,
      HasFDerivWithinAt f (0 : E →L[ℝ] F) (Metric.ball a r) x := by
    intro x hx
    have hx' : HasFDerivAt f (0 : E →L[ℂ] F) x := hs hx
    exact (hx'.restrictScalars ℝ).hasFDerivWithinAt
  filter_upwards [Metric.ball_mem_nhds a hr] with x hx
  have H : ‖f x - f a‖ ≤ (0 : ℝ) * ‖x - a‖ :=
    (convex_ball a r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun _ => (0 : E →L[ℝ] F)) hd (by intros; simp)
      (Metric.mem_ball_self hr) hx
  simpa [sub_eq_zero] using H

private theorem partialInverse {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] (L : E →L[ℂ] F) :
    ∃ R : F →L[ℂ] E, ∀ x, L (R (L x)) = L x := by
  let f := L.toLinearMap
  have hi : Function.Injective f.range.subtype := fun _ _ h => Subtype.ext h
  have ho : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective
    (f := f.range.subtype) (by first | exact hi | exact LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective
    (f := f.rangeRestrict) (by first | exact ho | exact LinearMap.range_eq_top.mpr ho)
  refine ⟨(r.comp s).toContinuousLinearMap, ?_⟩
  intro x
  let y := f.rangeRestrict x
  have hsy : s (f.range.subtype y) = y := by
    first | exact hs y | exact DFunLike.congr_fun hs y
  have hry : f.rangeRestrict (r y) = y := by
    first | exact hr y | exact DFunLike.congr_fun hr y
  change f (r (s (f.range.subtype y))) = f x
  rw [hsy]
  exact congrArg (fun z : f.range => (z : F)) hry

private theorem inverseAtIdentity [FiniteDimensional ℂ E] (f : E → E) (a : E)
    (hf : f a = 0) (hc : ContDiffAt ℂ 1 f a)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℂ E) a) :
    ∃ g : E → E, g 0 = a ∧ ContDiffAt ℂ 1 g 0 ∧
      HasFDerivAt g (ContinuousLinearMap.id ℂ E) 0 ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (0 : E), f (g y) = y) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let i := ContinuousLinearEquiv.refl ℂ E
  have hi : HasFDerivAt f (i : E →L[ℂ] E) a := hd
  have h : HasStrictFDerivAt f (i : E →L[ℂ] E) a := by
    apply hc.hasStrictFDerivAt hi <;> simp
  let g := h.localInverse f i a
  have hl : ∀ᶠ x in 𝓝 a, g (f x) = x := h.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (f a), f (g y) = y := h.eventually_right_inverse
  have hg : ContDiffAt ℂ 1 g (f a) := hc.to_localInverse hi (by simp)
  have hdg : HasFDerivAt g (ContinuousLinearMap.id ℂ E) (f a) :=
    h.to_localInverse.hasFDerivAt
  have h0 : g (f a) = a := hl.self_of_nhds
  rw [hf] at h0 hg hdg hr
  exact ⟨g, h0, hg, hdg, hl, hr⟩

/-- A projection onto the image of L remains injective on the nearby
translates of that image by A. -/
private theorem projectionInjective
    (A : E → (E →L[ℂ] E)) (a : E) (ha : A a = ContinuousLinearMap.id ℂ E)
    (hc : ContinuousAt A a) (L : E →L[ℂ] (E →L[ℂ] E))
    (R : (E →L[ℂ] E) →L[ℂ] E) (hR : ∀ v, L (R (L v)) = L v) :
    ∀ᶠ x in 𝓝 a, ∀ v, (L.comp R) ((A x).comp (L v)) = 0 →
      (A x).comp (L v) = 0 := by
  let M := L.comp R
  let I := ContinuousLinearMap.id ℂ E
  have ht : Tendsto (fun x => ‖M‖ * ‖I - A x‖) (𝓝 a)
      (𝓝 (‖M‖ * ‖I - A a‖)) :=
    continuousAt_const.mul (continuousAt_const.sub hc).norm
  have hb : ‖M‖ * ‖I - A a‖ < 1 := by simp [I, ha]
  have hs : ∀ᶠ x in 𝓝 a, ‖M‖ * ‖I - A x‖ < 1 :=
    ht.eventually (Iio_mem_nhds hb)
  filter_upwards [hs] with x hx
  intro v hv
  change M ((A x).comp (L v)) = 0 at hv
  have he : (I - A x).comp (L v) = L v - (A x).comp (L v) := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  have hm : M ((I - A x).comp (L v)) = L v := by
    rw [he, map_sub, hv, sub_zero]
    exact hR v
  by_cases hz : L v = 0
  · simp [hz]
  exfalso
  apply lt_irrefl ‖L v‖
  calc
    ‖L v‖ = ‖M ((I - A x).comp (L v))‖ := congrArg norm hm.symm
    _ ≤ ‖M‖ * ‖(I - A x).comp (L v)‖ := M.le_opNorm _
    _ ≤ ‖M‖ * (‖I - A x‖ * ‖L v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (I - A x) (L v))
        (norm_nonneg M)
    _ = ‖M‖ * ‖I - A x‖ * ‖L v‖ := (mul_assoc _ _ _).symm
    _ < 1 * ‖L v‖ := mul_lt_mul_of_pos_right hx (norm_pos_iff.mpr hz)
    _ = ‖L v‖ := one_mul _

/-- Local coordinates on the identity fiber of a differentiable
representation. The translation formula for its derivative supplies
the constant-rank property used here. -/
private theorem fiberChart [FiniteDimensional ℂ E]
    (A : E → (E →L[ℂ] E)) (a : E) (hA : ContDiffAt ℂ 1 A a)
    (ha : A a = ContinuousLinearMap.id ℂ E)
    (ht : ∀ᶠ x in 𝓝 a, ∀ v : E, ∃ w : E,
      fderiv ℂ A x v = (A x).comp (fderiv ℂ A a w)) :
    let K := LinearMap.ker (fderiv ℂ A a).toLinearMap
    ∃ (p : E →L[ℂ] K) (u : K → E), u 0 = a ∧ ContDiffAt ℂ 1 u 0 ∧
      HasFDerivAt u K.subtypeL 0 ∧
      (∀ᶠ v in 𝓝 (0 : K), A (u v) = A a ∧ p (u v - a) = v) ∧
      (∀ᶠ x in 𝓝 a, A x = A a → u (p (x - a)) = x) := by
  let L := fderiv ℂ A a
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨R, hR⟩ := partialInverse L
  let D := ContinuousLinearMap.id ℂ E - R.comp L
  have hD (x : E) : L (D x) = 0 := by
    change L (x - R (L x)) = 0
    rw [map_sub, hR, sub_self]
  let p : E →L[ℂ] K := D.codRestrict K hD
  let f : E → E := fun x => D (x - a) + R (A x - A a)
  have hf : f a = 0 := by simp [f]
  have hc : ContDiffAt ℂ 1 f a := by
    have h₁ : ContDiffAt ℂ 1 (fun x : E => x - a) a :=
      contDiffAt_id.sub contDiffAt_const
    have h₂ : ContDiffAt ℂ 1 (fun x => A x - A a) a := hA.sub contDiffAt_const
    exact (D.contDiff.contDiffAt.comp a h₁).add (R.contDiff.contDiffAt.comp a h₂)
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℂ E) a := by
    have hi : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℂ E) a :=
      hasFDerivAt_id _
    have h₁ := hi.sub_const a
    have h₂ : HasFDerivAt (fun x => A x - A a) L a :=
      (hA.differentiableAt (by simp)).hasFDerivAt.sub_const _
    have H := (D.hasFDerivAt.comp a h₁).add (R.hasFDerivAt.comp a h₂)
    have hd' : D.comp (ContinuousLinearMap.id ℂ E) + R.comp L =
        ContinuousLinearMap.id ℂ E := by
      apply ContinuousLinearMap.ext
      intro x
      exact sub_add_cancel x (R (L x))
    rw [hd'] at H
    exact H
  obtain ⟨g, hg, hgc, hgd, hgf, hfg⟩ := inverseAtIdentity f a hf hc hd
  let u : K → E := fun v => g v.val
  have hu : u 0 = a := hg
  have huc : ContDiffAt ℂ 1 u 0 := hgc.comp (0 : K) K.subtypeL.contDiff.contDiffAt
  have hud : HasFDerivAt u K.subtypeL 0 := by
    have h₀ : HasFDerivAt g (ContinuousLinearMap.id ℂ E) (K.subtypeL 0) := hgd
    simpa [u, Function.comp_def] using h₀.comp (0 : K) K.subtypeL.hasFDerivAt
  have hun : Tendsto u (𝓝 (0 : K)) (𝓝 a) := by
    have hn := hud.continuousAt
    unfold ContinuousAt at hn
    rw [hu] at hn
    exact hn
  have hs : Tendsto K.subtypeL (𝓝 (0 : K)) (𝓝 (0 : E)) :=
    K.subtypeL.continuous.tendsto _
  have hv : ∀ᶠ v in 𝓝 (0 : K), f (u v) = v.val := hs.eventually hfg
  let M := L.comp R
  have hm : ∀ᶠ v in 𝓝 (0 : K), M ((A ∘ u) v) = M (A a) := by
    filter_upwards [hv] with v ev
    change f (u v) = v.val at ev
    have q := congrArg L ev
    change L (D (u v - a) + R (A (u v) - A a)) = L v.val at q
    rw [map_add, hD, zero_add, show L v.val = 0 from v.property] at q
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact q
  have hp := projectionInjective A a ha hA.continuousAt L R hR
  have hz : ∀ᶠ v in 𝓝 (0 : K),
      HasFDerivAt (A ∘ u) (0 : K →L[ℂ] (E →L[ℂ] E)) v := by
    filter_upwards [hun.eventually ht, hun.eventually hp,
      hun.eventually (hA.eventually (by simp)), huc.eventually (by simp),
      eventually_eventually_nhds.mpr hm] with v htv hpv hav huv hmv
    change ContDiffAt ℂ 1 A (u v) at hav
    change ContDiffAt ℂ 1 u v at huv
    change ∀ᶠ y in 𝓝 v, M ((A ∘ u) y) = M (A a) at hmv
    let N := (fderiv ℂ A (u v)).comp (fderiv ℂ u v)
    have hn : HasFDerivAt (A ∘ u) N v :=
      (hav.differentiableAt (by simp)).hasFDerivAt.comp v
        (huv.differentiableAt (by simp)).hasFDerivAt
    have hmc : HasFDerivAt (fun _ : K => M (A a)) (M.comp N) v := by
      apply (M.hasFDerivAt.comp v hn).congr_of_eventuallyEq
      exact hmv.mono fun _ h => h.symm
    have hmn : M.comp N = 0 := hmc.unique (hasFDerivAt_const _ _)
    have hn0 : N = 0 := by
      apply ContinuousLinearMap.ext
      intro t
      have ht0 : M (N t) = 0 := DFunLike.congr_fun hmn t
      obtain ⟨w, hw⟩ := htv (fderiv ℂ u v t)
      change N t = (A (u v)).comp (L w) at hw
      rw [hw] at ht0
      exact hw.trans (hpv w ht0)
    rw [hn0] at hn
    exact hn
  have hcentral : ∀ᶠ v in 𝓝 (0 : K), A (u v) = A a := by
    simpa only [Function.comp_apply, hu] using constantNear hz
  refine ⟨p, u, hu, huc, hud, ?_, ?_⟩
  · filter_upwards [hv, hcentral] with v ev ec
    change D (u v - a) + R (A (u v) - A a) = v.val at ev
    change A (u v) = A a at ec
    refine ⟨ec, Subtype.ext ?_⟩
    change D (u v - a) = v.val
    rw [ec, sub_self, map_zero, add_zero] at ev
    exact ev
  · filter_upwards [hgf] with x hx
    intro he
    change g (D (x - a)) = x
    change g (D (x - a) + R (A x - A a)) = x at hx
    rw [he, sub_self, map_zero, add_zero] at hx
    exact hx

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Conjugation written in the identity chart. -/
def conjugation (c : OpenPartialHomeomorph G E) (g : G) (x : E) : E :=
  c (MulAut.conj g (c.symm x))

/-- The adjoint transformation on the tangent space at the identity. -/
def adjoint (c : OpenPartialHomeomorph G E) (g : G) : E →L[ℂ] E :=
  fderiv ℂ (conjugation c g) (c 1)

def adjointField (c : OpenPartialHomeomorph G E) (x : E) : E →L[ℂ] E :=
  adjoint c (c.symm x)

/-- The bracket in identity coordinates, with convention
[X,Y] = d(Ad)₁(X)(Y). -/
def infinitesimal (c : OpenPartialHomeomorph G E) : E →L[ℂ] (E →L[ℂ] E) :=
  fderiv ℂ (adjointField c) (c 1)

/-- The subspace of vectors X for which [X,Y] vanishes for every Y. -/
def lieCenter (c : OpenPartialHomeomorph G E) : Submodule ℂ E :=
  LinearMap.ker (infinitesimal c).toLinearMap

/-- Mutually inverse continuous coordinate germs at the identity and zero.
The inverse laws and continuity hold throughout neighborhoods. -/
def Coordinates {H V : Type*} [One H] [Zero V] [TopologicalSpace H]
    [TopologicalSpace V] (e : H → V) (d : V → H) : Prop :=
  e 1 = 0 ∧ d 0 = 1 ∧
    (∀ᶠ y in 𝓝 (1 : H), ContinuousAt e y ∧ d (e y) = y) ∧
    (∀ᶠ x in 𝓝 (0 : V), ContinuousAt d x ∧ e (d x) = x)

/-- In the constructed coordinates the differential of the given
homomorphism is the linear inclusion of the central subspace.
The last two clauses assert injectivity and characterize its exact image. -/
def Identifies {H : Type*} [Group H] (c : OpenPartialHomeomorph G E)
    (i : H →* G) (d : lieCenter c → H) : Prop :=
  let f := fun x => c (i (d x))
  ContDiffAt ℂ 1 f 0 ∧ HasFDerivAt f (lieCenter c).subtypeL 0 ∧
    Function.Injective (fderiv ℂ f 0) ∧
    ∀ X : E, (∃ v : lieCenter c, fderiv ℂ f 0 v = X) ↔
      ∀ Y : E, infinitesimal c X Y = 0

private theorem identifiesOfDerivative {H : Type*} [Group H]
    (c : OpenPartialHomeomorph G E) (i : H →* G) (d : lieCenter c → H)
    (hc : ContDiffAt ℂ 1 (fun x => c (i (d x))) 0)
    (hd : HasFDerivAt (fun x => c (i (d x))) (lieCenter c).subtypeL 0) :
    Identifies c i d := by
  refine ⟨hc, hd, ?_, ?_⟩
  · rw [hd.fderiv]
    intro x y h
    exact Subtype.ext h
  · rw [hd.fderiv]
    intro X
    constructor
    · rintro ⟨v, rfl⟩ Y
      have h : infinitesimal c v.val = 0 := v.property
      exact DFunLike.congr_fun h Y
    · intro h
      have hx : X ∈ lieCenter c := by
        change infinitesimal c X = 0
        apply ContinuousLinearMap.ext
        exact h
      exact ⟨⟨X, hx⟩, rfl⟩

private structure Regular (c : OpenPartialHomeomorph G E) : Prop where
  one : (1 : G) ∈ c.source
  shift (b d : G) (x : E) (hx : x ∈ c.target)
      (hs : b * c.symm x * d ∈ c.source) :
    DifferentiableAt ℂ (fun y => c (b * c.symm y * d)) x
  division : DifferentiableAt ℂ
    (fun p : E × E => c (c.symm p.1 * (c.symm p.2)⁻¹)) (c 1, c 1)
  joint : ContDiffAt ℂ ∞
    (Function.uncurry (fun x : E => conjugation c (c.symm x))) (c 1, c 1)

/-- The coordinate regularity follows from the holomorphic group operations. -/
private theorem chartRegular [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G]
    (hmul : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.1 * p.2))
    (hinv : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun g : G => g⁻¹)) :
    Regular (chartAt E (1 : G)) := by
  let c := chartAt E (1 : G)
  have h₁ : (1 : G) ∈ c.source := mem_chart_source E _
  have en : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ c c.source := contMDiffOn_chart
  have de : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have enc (g : G) (hg : g ∈ c.source) :=
    (en g hg).contMDiffAt (c.open_source.mem_nhds hg)
  have dec (x : E) (hx : x ∈ c.target) :=
    (de x hx).contMDiffAt (c.open_target.mem_nhds hx)
  have mulMap {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {x : V} {f g : V → G}
      (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f x)
      (hg : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ g x) :
      ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ (fun y => f y * g y) x := by
    let t : V → G × G := fun y => (f y, g y)
    have ht : ContMDiffAt 𝓘(ℂ,V) (𝓘(ℂ,E).prod 𝓘(ℂ,E)) ∞ t x :=
      hf.prodMk hg
    have hm := hmul (t x)
    exact hm.comp x ht
  have inChart {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {x : V} {f : V → G}
      (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f x)
      (hx : f x ∈ c.source) : ContDiffAt ℂ ∞ (fun y => c (f y)) x := by
    exact contMDiffAt_iff_contDiffAt.mp ((enc (f x) hx).comp x hf)
  have hf : ContDiffAt ℂ ∞ (fun p : E × E => p.1) (c 1, c 1) :=
    contDiff_fst.contDiffAt
  have hs : ContDiffAt ℂ ∞ (fun p : E × E => p.2) (c 1, c 1) :=
    contDiff_snd.contDiffAt
  have hd := dec (c 1) (c.map_source h₁)
  have hp := hd.comp (c 1, c 1) hf.contMDiffAt
  have hq := hd.comp (c 1, c 1) hs.contMDiffAt
  refine ⟨h₁, ?_, ?_, ?_⟩
  · intro b d x hx hbd
    have hb : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : E => b) x :=
      contMDiffAt_const
    have hd' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : E => d) x :=
      contMDiffAt_const
    have h := mulMap (mulMap hb (dec x hx)) hd'
    exact (inChart h hbd).differentiableAt (by simp)
  · have hi := (hinv _).comp (c 1, c 1) hq
    have h := mulMap hp hi
    have hh : c.symm (c 1) * (c.symm (c 1))⁻¹ ∈ c.source := by
      rw [mul_inv_cancel]
      exact h₁
    exact (inChart h hh).differentiableAt (by simp)
  · have hi := (hinv _).comp (c 1, c 1) hp
    have h := mulMap (mulMap hp hq) hi
    have hh : c.symm (c 1) * c.symm (c 1) * (c.symm (c 1))⁻¹ ∈ c.source := by
      simpa only [c.left_inv h₁, mul_one, inv_one] using h₁
    exact inChart h hh

variable [IsTopologicalGroup G] {c : OpenPartialHomeomorph G E}

private theorem conjugationBase (r : Regular c) (g : G) :
    conjugation c g (c 1) = c 1 := by
  simp only [conjugation, c.left_inv r.one, map_one]

private theorem conjugationDiff (r : Regular c) (g : G) :
    DifferentiableAt ℂ (conjugation c g) (c 1) :=
  r.shift g g⁻¹ (c 1) (c.map_source r.one)
    (by simpa only [c.left_inv r.one, mul_one, mul_inv_cancel] using r.one)

private theorem conjugationContinuous (g : G) :
    Continuous (fun y : G => MulAut.conj g y) :=
  (continuous_const.mul continuous_id).mul continuous_const

private theorem conjugationNear (r : Regular c) (g : G) :
    ∀ᶠ x in 𝓝 (c 1), MulAut.conj g (c.symm x) ∈ c.source := by
  have h : ContinuousAt (fun x => MulAut.conj g (c.symm x)) (c 1) :=
    (conjugationContinuous g).continuousAt.comp
      (c.symm.continuousAt (c.map_source r.one))
  have ht : Tendsto (fun x => MulAut.conj g (c.symm x)) (𝓝 (c 1)) (𝓝 (1 : G)) := by
    simpa only [ContinuousAt, c.left_inv r.one, map_one] using h
  exact ht.eventually (c.open_source.mem_nhds r.one)

private theorem adjointMul (r : Regular c) (g h : G) :
    adjoint c (g * h) = (adjoint c g).comp (adjoint c h) := by
  have hd : HasFDerivAt (conjugation c g) (adjoint c g) (conjugation c h (c 1)) := by
    rw [conjugationBase r]
    exact (conjugationDiff r g).hasFDerivAt
  have he : conjugation c (g * h) =ᶠ[𝓝 (c 1)]
      conjugation c g ∘ conjugation c h := by
    filter_upwards [conjugationNear r h] with x hx
    change c (MulAut.conj (g * h) (c.symm x)) =
      c (MulAut.conj g (c.symm (c (MulAut.conj h (c.symm x)))))
    rw [c.left_inv hx]
    simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]
  exact ((hd.comp (c 1) (conjugationDiff r h).hasFDerivAt).congr_of_eventuallyEq he).fderiv

private theorem adjointCentral (r : Regular c) {g : G} (hg : g ∈ Subgroup.center G) :
    adjoint c g = ContinuousLinearMap.id ℂ E := by
  have he : conjugation c g =ᶠ[𝓝 (c 1)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source r.one)] with x hx
    change c (g * c.symm x * g⁻¹) = x
    rw [← Subgroup.mem_center_iff.mp hg (c.symm x), mul_assoc, mul_inv_cancel,
      mul_one, c.right_inv hx]
  have hi : HasFDerivAt (id : E → E) (ContinuousLinearMap.id ℂ E) (c 1) :=
    hasFDerivAt_id _
  exact (hi.congr_of_eventuallyEq he).fderiv

private def offset (c : OpenPartialHomeomorph G E) (x y : E) : G :=
  (c.symm x)⁻¹ * c.symm y

private theorem offsetFacts (r : Regular c) {x : E} (hx : x ∈ c.target) :
    Tendsto (offset c x) (𝓝 x) (𝓝 (1 : G)) ∧
    (c ∘ offset c x) x = c 1 ∧ DifferentiableAt ℂ (c ∘ offset c x) x := by
  have h : ContinuousAt (offset c x) x :=
    continuousAt_const.mul (c.symm.continuousAt hx)
  refine ⟨?_, by simp [offset], ?_⟩
  · simpa only [ContinuousAt, offset, inv_mul_cancel] using h
  · have hd := r.shift (c.symm x)⁻¹ 1 x hx (by simpa using r.one)
    simpa only [Function.comp_def, offset, mul_one] using hd

/-- A conjugation with identity differential fixes a neighborhood of
one. Translation makes the displacement map have zero differential
throughout this neighborhood. Connectedness propagates commutation
to the whole group. -/
private theorem centralOfAdjoint [ConnectedSpace G] (r : Regular c) {g : G}
    (hg : adjoint c g = ContinuousLinearMap.id ℂ E) : g ∈ Subgroup.center G := by
  let φ := MulAut.conj g
  let δ : G → G := fun y => φ y * y⁻¹
  let F : E → E := fun x => c (δ (c.symm x))
  have hδ : δ 1 = 1 := by simp [δ]
  have hc : Continuous δ := (conjugationContinuous g).mul continuous_inv
  have hF : F (c 1) = c 1 := by simp only [F, c.left_inv r.one, hδ]
  have h₀ : HasFDerivAt F (0 : E →L[ℂ] E) (c 1) := by
    let q : E × E → E := fun p => c (c.symm p.1 * (c.symm p.2)⁻¹)
    have dq : HasFDerivAt q (fderiv ℂ q (c 1, c 1)) (c 1, c 1) :=
      r.division.hasFDerivAt
    have chain {f : E → E × E} {D : E →L[ℂ] (E × E)}
        (df : HasFDerivAt f D (c 1)) (hf : f (c 1) = (c 1, c 1)) :
        HasFDerivAt (q ∘ f) ((fderiv ℂ q (c 1, c 1)).comp D) (c 1) := by
      have dq' : HasFDerivAt q (fderiv ℂ q (c 1, c 1)) (f (c 1)) := by
        rw [hf]
        exact dq
      exact dq'.comp (c 1) df
    have hi : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℂ E) (c 1) :=
      hasFDerivAt_id _
    have he : q ∘ (fun x : E => (x, x)) = fun _ : E => c 1 := by
      funext x
      simp only [Function.comp_apply, q, mul_inv_cancel]
    have hd := chain (hi.prodMk hi) rfl
    rw [he] at hd
    have he₀ := hd.unique (hasFDerivAt_const _ _)
    have dφ : HasFDerivAt (conjugation c g) (ContinuousLinearMap.id ℂ E) (c 1) := by
      rw [← hg]
      exact (conjugationDiff r g).hasFDerivAt
    have H := chain (dφ.prodMk hi) (by
      change (conjugation c g (c 1), c 1) = (c 1, c 1)
      rw [conjugationBase r])
    rw [he₀] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [conjugationNear r g] with x hx
    change φ (c.symm x) ∈ c.source at hx
    change c (φ (c.symm x) * (c.symm x)⁻¹) =
      c (c.symm (c (φ (c.symm x))) * (c.symm x)⁻¹)
    rw [c.left_inv hx]
  have hs : ∀ᶠ y in 𝓝 (1 : G), y ∈ c.source ∧ δ y ∈ c.source := by
    have ht : Tendsto δ (𝓝 (1 : G)) (𝓝 (1 : G)) := by
      simpa only [hδ] using hc.tendsto (1 : G)
    filter_upwards [c.open_source.mem_nhds r.one,
      ht.eventually (c.open_source.mem_nhds r.one)] with y hy hy'
    exact ⟨hy, hy'⟩
  have td : Tendsto c.symm (𝓝 (c 1)) (𝓝 (1 : G)) := by
    simpa only [ContinuousAt, c.left_inv r.one] using
      c.symm.continuousAt (c.map_source r.one)
  have hz : ∀ᶠ x in 𝓝 (c 1), HasFDerivAt F (0 : E →L[ℂ] E) x := by
    filter_upwards [c.open_target.mem_nhds (c.map_source r.one), td.eventually hs]
      with x hx hxs
    let b := c.symm x
    let w := c ∘ offset c x
    let T : E → E := fun v => c (φ b * c.symm v * b⁻¹)
    obtain ⟨hk, hw, dw⟩ := offsetFacts r hx
    have hw₀ : w x = c 1 := hw
    have df : HasFDerivAt F (0 : E →L[ℂ] E) (w x) := by
      rw [hw₀]
      exact h₀
    have dt : DifferentiableAt ℂ T (F (w x)) := by
      rw [hw₀, hF]
      exact r.shift (φ b) b⁻¹ (c 1) (c.map_source r.one)
        (by rw [c.left_inv r.one, mul_one]; exact hxs.2)
    have he : F =ᶠ[𝓝 x] T ∘ F ∘ w := by
      filter_upwards [hk.eventually hs] with y hy
      change c (δ (c.symm y)) =
        c (φ b * c.symm (c (δ (c.symm (c (offset c x y))))) * b⁻¹)
      rw [c.left_inv hy.1, c.left_inv hy.2]
      have hby : b * offset c x y = c.symm y := mul_inv_cancel_left _ _
      have hδ' : δ (b * offset c x y) = φ b * δ (offset c x y) * b⁻¹ := by
        simp only [δ, map_mul, mul_inv_rev, mul_assoc]
      rw [hby] at hδ'
      rw [hδ']
    have H := (dt.hasFDerivAt.comp x (df.comp x dw.hasFDerivAt)).congr_of_eventuallyEq he
    simpa using H
  have hnear := constantNear hz
  have te : Tendsto c (𝓝 (1 : G)) (𝓝 (c 1)) := c.continuousAt r.one
  have hfix : ∀ᶠ y in 𝓝 (1 : G), φ y = y := by
    filter_upwards [hs, te.eventually hnear] with y hy h
    change F (c y) = F (c 1) at h
    have e := h.trans hF
    change c (δ (c.symm (c y))) = c 1 at e
    rw [c.left_inv hy.1] at e
    have e' := congrArg (fun t => c.symm t) e
    rw [c.left_inv hy.2, c.left_inv r.one] at e'
    exact mul_inv_eq_one.mp e'
  have hall : ∀ y : G, φ y = y := by
    apply propagate (P := fun y => φ y = y) (1 : G) (map_one φ)
    intro y
    have ht : Tendsto (fun z : G => y⁻¹ * z) (𝓝 y) (𝓝 (1 : G)) := by
      have h : ContinuousAt (fun z : G => y⁻¹ * z) y :=
        continuousAt_const.mul continuousAt_id
      simpa only [ContinuousAt, inv_mul_cancel] using h
    filter_upwards [ht.eventually hfix] with z hz'
    change φ (y⁻¹ * z) = y⁻¹ * z at hz'
    have e : φ z = φ y * (y⁻¹ * z) := by
      rw [← hz', ← map_mul, mul_inv_cancel_left]
    constructor
    · intro h
      exact mul_right_cancel (e.symm.trans (h.trans (mul_inv_cancel_left y z).symm))
    · intro h
      rw [e, h, mul_inv_cancel_left]
  apply Subgroup.mem_center_iff.mpr
  intro y
  have h : g * y * g⁻¹ = y := hall y
  calc
    y * g = g * y * g⁻¹ * g := congrArg (fun t => t * g) h.symm
    _ = g * y := by rw [mul_assoc, inv_mul_cancel, mul_one]

private theorem adjointRegular (r : Regular c) :
    ContDiffAt ℂ 1 (adjointField c) (c 1) := by
  exact ContDiffAt.fderiv (f := fun x : E => conjugation c (c.symm x))
    (g := fun _ : E => c 1) r.joint contDiffAt_const (by simp)

/-- Differentiate Ad(xy) = Ad(x) Ad(y) in the second variable. -/
private theorem adjointTranslation (r : Regular c) :
    ∀ᶠ x in 𝓝 (c 1), ∀ v : E, ∃ w : E,
      fderiv ℂ (adjointField c) x v =
        (adjointField c x).comp (fderiv ℂ (adjointField c) (c 1) w) := by
  filter_upwards [c.open_target.mem_nhds (c.map_source r.one)] with x hx
  let A := adjointField c
  let b := c.symm x
  let w := c ∘ offset c x
  let S : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
    ContinuousLinearMap.compL ℂ E E E (A x)
  obtain ⟨ht, hw, hd⟩ := offsetFacts r hx
  have he : A =ᶠ[𝓝 x] S ∘ A ∘ w := by
    filter_upwards [ht.eventually (c.open_source.mem_nhds r.one)] with y hy
    change adjoint c (c.symm y) =
      (adjoint c b).comp (adjoint c (c.symm (c (offset c x y))))
    rw [c.left_inv hy, ← adjointMul r]
    have h : b * offset c x y = c.symm y := mul_inv_cancel_left _ _
    rw [h]
  have h₀ : HasFDerivAt A (fderiv ℂ A (c 1)) (w x) := by
    change HasFDerivAt A (fderiv ℂ A (c 1)) ((c ∘ offset c x) x)
    rw [hw]
    exact ((adjointRegular r).differentiableAt (by simp)).hasFDerivAt
  have H := (S.hasFDerivAt.comp x (h₀.comp x hd.hasFDerivAt)).congr_of_eventuallyEq he
  intro v
  refine ⟨fderiv ℂ w x v, ?_⟩
  exact DFunLike.congr_fun H.fderiv v

private theorem centralSubset (Z : Subgroup G)
    (hZ : (Z : Set G) = connectedComponentIn (Subgroup.center G : Set G) (1 : G)) :
    Z ≤ Subgroup.center G := by
  change (Z : Set G) ⊆ (Subgroup.center G : Set G)
  rw [hZ]
  apply connectedComponentIn_subset

/-- The identity fiber of Ad is the center. The connected image of a
small ball about zero in its chart lies in the identity component. -/
private theorem centerChart [FiniteDimensional ℂ E] [ConnectedSpace G]
    (r : Regular c) (Z : Subgroup G)
    (hZ : (Z : Set G) = connectedComponentIn (Subgroup.center G : Set G) (1 : G)) :
    ∃ (p : E →L[ℂ] lieCenter c) (d : lieCenter c → Z),
      Coordinates (fun z : Z => p (c (z : G) - c 1)) d ∧ Identifies c Z.subtype d := by
  classical
  let K := lieCenter c
  let a := c 1
  let A := adjointField c
  have ha : A a = ContinuousLinearMap.id ℂ E := by
    change adjoint c (c.symm (c 1)) = _
    rw [c.left_inv r.one]
    exact adjointCentral r (Subgroup.one_mem _)
  have slice : ∃ (p : E →L[ℂ] K) (u : K → E),
      u 0 = a ∧ ContDiffAt ℂ 1 u 0 ∧ HasFDerivAt u K.subtypeL 0 ∧
      (∀ᶠ v in 𝓝 (0 : K), A (u v) = A a ∧ p (u v - a) = v) ∧
      (∀ᶠ x in 𝓝 a, A x = A a → u (p (x - a)) = x) := by
    exact fiberChart A a (adjointRegular r) ha (adjointTranslation r)
  obtain ⟨p, u, hu, huc, hud, hf, hb⟩ := slice
  let z : K → G := fun v => c.symm (u v)
  have hz₀ : z 0 = 1 := by
    change c.symm (u 0) = 1
    rw [hu]
    exact c.left_inv r.one
  have ht : Tendsto u (𝓝 (0 : K)) (𝓝 a) := by
    have hn : ContinuousAt u (0 : K) := hud.continuousAt
    unfold ContinuousAt at hn
    rw [hu] at hn
    exact hn
  have htarget : ∀ᶠ v in 𝓝 (0 : K), u v ∈ c.target :=
    ht.eventually (c.open_target.mem_nhds (c.map_source r.one))
  have hz : ∀ᶠ v in 𝓝 (0 : K), ContinuousAt z v ∧ z v ∈ Subgroup.center G := by
    filter_upwards [htarget, huc.eventually (by simp), hf] with v hv hc he
    change ContDiffAt ℂ 1 u v at hc
    change u v ∈ c.target at hv
    change A (u v) = A a ∧ p (u v - a) = v at he
    have cv : ContinuousAt u v := hc.continuousAt
    exact ⟨(c.symm.continuousAt hv).comp cv,
      centralOfAdjoint r (g := z v) (he.1.trans ha)⟩
  have hm : ∀ᶠ v in 𝓝 (0 : K), z v ∈ Z := by
    letI := NormedSpace.restrictScalars ℝ ℂ K
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hz
    let B := Metric.ball (0 : K) ε
    have hB (v : K) (hv : v ∈ B) : ContinuousAt z v ∧ z v ∈ Subgroup.center G := hs hv
    have hp : IsPreconnected (z '' B) :=
      (convex_ball (0 : K) ε).isPreconnected.image z
        (fun v hv => (hB v hv).1.continuousWithinAt)
    have h₁ : (1 : G) ∈ z '' B := ⟨0, Metric.mem_ball_self hε, hz₀⟩
    have hsub : z '' B ⊆ (Subgroup.center G : Set G) := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hB v hv).2
    have hinc : z '' B ⊆ (Z : Set G) := by
      rw [hZ]
      exact hp.subset_connectedComponentIn h₁ hsub
    filter_upwards [Metric.ball_mem_nhds (0 : K) hε] with v hv
    exact hinc ⟨v, hv, rfl⟩
  let d : K → Z := fun v => if h : z v ∈ Z then ⟨z v, h⟩ else 1
  have hd : ∀ᶠ v in 𝓝 (0 : K), (d v : G) = z v := by
    filter_upwards [hm] with v hv
    simp [d, hv]
  have hdc : ∀ᶠ v in 𝓝 (0 : K), ContinuousAt d v := by
    filter_upwards [hz, eventually_eventually_nhds.mpr hd] with v hv he
    change ∀ᶠ w in 𝓝 v, (d w : G) = z w at he
    have he' : z =ᶠ[𝓝 v] (fun w => (d w : G)) := he.mono fun _ hw => hw.symm
    have hc : ContinuousAt (fun w => (d w : G)) v := hv.1.congr he'
    have hn : 𝓝 (d v) = Filter.comap (Subtype.val : Z → G) (𝓝 (d v : G)) :=
      nhds_subtype_eq_comap
    rw [ContinuousAt, hn, tendsto_comap_iff]
    exact hc
  have heq : (fun v : K => c (d v : G)) =ᶠ[𝓝 0] u := by
    filter_upwards [hd, htarget] with v hv hvt
    change (d v : G) = z v at hv
    rw [hv]
    exact c.right_inv hvt
  let e : Z → K := fun y => p (c (y : G) - a)
  have he₁ : e 1 = 0 := by
    change p (a - a) = 0
    rw [sub_self, map_zero]
  have valc : Continuous (Subtype.val : Z → G) := continuous_subtype_val
  have tv : Tendsto (Subtype.val : Z → G) (𝓝 (1 : Z)) (𝓝 (1 : G)) := valc.tendsto _
  have tc : Tendsto (fun y : Z => c (y : G)) (𝓝 (1 : Z)) (𝓝 a) :=
    (show Tendsto c (𝓝 (1 : G)) (𝓝 a) from c.continuousAt r.one).comp tv
  have ec (y : Z) (hy : (y : G) ∈ c.source) : ContinuousAt e y := by
    have hchart : ContinuousAt (fun z : Z => c (z : G)) y :=
      (c.continuousAt hy).comp valc.continuousAt
    have hsub : ContinuousAt (fun z : Z => c (z : G) - a) y :=
      hchart.sub continuousAt_const
    exact p.continuous.continuousAt.comp hsub
  have te : Tendsto e (𝓝 (1 : Z)) (𝓝 (0 : K)) := by
    have hn := ec 1 r.one
    unfold ContinuousAt at hn
    rw [he₁] at hn
    exact hn
  refine ⟨p, d, ⟨he₁, Subtype.ext (hd.self_of_nhds.trans hz₀), ?_, ?_⟩, ?_⟩
  · filter_upwards [tv.eventually (c.open_source.mem_nhds r.one), tc.eventually hb,
      te.eventually hd] with y hy hyb hyd
    change (d (e y) : G) = z (e y) at hyd
    have he : A (c (y : G)) = A a := by
      change adjoint c (c.symm (c (y : G))) = A a
      rw [c.left_inv hy, ha]
      exact adjointCentral r ((centralSubset Z hZ) y.property)
    refine ⟨ec y hy, Subtype.ext (hyd.trans ?_)⟩
    change c.symm (u (p (c (y : G) - a))) = (y : G)
    rw [hyb he, c.left_inv hy]
  · filter_upwards [hdc, heq, hf] with v hv he hf'
    refine ⟨hv, ?_⟩
    change c (d v : G) = u v at he
    change p (c (d v : G) - a) = v
    rw [he]
    exact hf'.2
  · exact identifiesOfDerivative c Z.subtype d
      (huc.congr_of_eventuallyEq heq) (hud.congr_of_eventuallyEq heq)

section Cover

variable {H : Type*} [Group H] [TopologicalSpace H]
    {U : Type*} [Group U] [TopologicalSpace U]

private theorem coveringSection (q : U →* H) (hq : IsCoveringMap q) :
    ∃ s : H → U, s 1 = 1 ∧
      (∀ᶠ x in 𝓝 (1 : U), s (q x) = x) ∧
      (∀ᶠ y in 𝓝 (1 : H), ContinuousAt s y ∧ q (s y) = y) := by
  obtain ⟨e, he, heq⟩ := hq.isLocalHomeomorph (1 : U)
  have h : ∀ᶠ x in 𝓝 (1 : U), q x = e x :=
    Filter.Eventually.of_forall fun x => congrFun heq x
  have h₁ : e 1 = 1 := h.self_of_nhds.symm.trans q.map_one
  have ht : (1 : H) ∈ e.target := h₁ ▸ e.map_source he
  have hs : e.symm 1 = 1 := (congrArg e.symm h₁.symm).trans (e.left_inv he)
  have ts : Tendsto e.symm (𝓝 (1 : H)) (𝓝 (1 : U)) := by
    simpa only [ContinuousAt, hs] using e.symm.continuousAt ht
  refine ⟨e.symm, hs, ?_, ?_⟩
  · filter_upwards [h, e.open_source.mem_nhds he] with x hx hx'
    rw [hx, e.left_inv hx']
  · filter_upwards [ts.eventually h, e.open_target.mem_nhds ht] with y hy hy'
    exact ⟨e.symm.continuousAt hy', hy.trans (e.right_inv hy')⟩

variable [IsTopologicalGroup U] [PreconnectedSpace U]

/-- The commutator takes values in the kernel. The local covering
section isolates one in the kernel. Translating by the inverse of a
commutator value gives local constancy, and connectedness gives the
identity value everywhere. -/
private theorem coveringCommutes (comm : ∀ x y : H, x * y = y * x)
    (q : U →* H) (s : H → U) (hs : s 1 = 1)
    (hlocal : ∀ᶠ x in 𝓝 (1 : U), s (q x) = x) :
    ∀ x y : U, x * y = y * x := by
  let b : U × U → U := fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹
  have cb : Continuous b :=
    ((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
      (continuous_inv.comp continuous_snd)
  have hk (p : U × U) : q (b p) = 1 := by
    dsimp only [b]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      comm (q p.1) (q p.2), mul_assoc (q p.2) (q p.1) (q p.1)⁻¹,
      mul_inv_cancel, mul_one, mul_inv_cancel]
  have hz : ∀ p : U × U, b p = 1 := by
    apply propagate (P := fun p => b p = 1) (1, 1) (by simp [b])
    intro p
    have ht : Tendsto (fun r => b r * (b p)⁻¹) (𝓝 p) (𝓝 (1 : U)) := by
      have hc : ContinuousAt (fun r => b r * (b p)⁻¹) p :=
        cb.continuousAt.mul continuousAt_const
      simpa only [ContinuousAt, mul_inv_cancel] using hc
    filter_upwards [ht.eventually hlocal] with r hr
    have he : b r * (b p)⁻¹ = 1 := by
      have H : s (q (b r * (b p)⁻¹)) = b r * (b p)⁻¹ := hr
      rw [map_mul, map_inv, hk, hk, inv_one, mul_one, hs] at H
      exact H.symm
    rw [mul_inv_eq_one.mp he]
  intro x y
  have hxy : x * y * x⁻¹ = y := mul_inv_eq_one.mp (hz (x, y))
  calc
    x * y = x * y * x⁻¹ * x := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = y * x := by rw [hxy]

private theorem liftChart (i : H →* G) {e : H → lieCenter c}
    {d : lieCenter c → H} (he : Coordinates e d) (hd : Identifies c i d)
    (comm : ∀ x y : H, x * y = y * x) (q : U →* H) (hq : IsCoveringMap q) :
    (∀ x y : U, x * y = y * x) ∧
      ∃ b : lieCenter c → U, Coordinates (e ∘ q) b ∧
        HasFDerivAt (e ∘ q ∘ b) (ContinuousLinearMap.id ℂ (lieCenter c)) 0 ∧
        Identifies c (i.comp q) b := by
  obtain ⟨s, hs, hl, hr⟩ := coveringSection q hq
  let b := s ∘ d
  have td : Tendsto d (𝓝 (0 : lieCenter c)) (𝓝 (1 : H)) := by
    simpa only [ContinuousAt, he.2.1] using he.2.2.2.self_of_nhds.1
  have tq : Tendsto q (𝓝 (1 : U)) (𝓝 (1 : H)) := by
    simpa only [map_one] using hq.continuous.tendsto (1 : U)
  have hb : ∀ᶠ v in 𝓝 (0 : lieCenter c), q (b v) = d v :=
    (td.eventually hr).mono fun _ h => h.2
  refine ⟨coveringCommutes comm q s hs hl, b, ?_, ?_, ?_⟩
  · refine ⟨by simp only [Function.comp_apply, map_one, he.1],
      by simp only [b, Function.comp_apply, he.2.1, hs], ?_, ?_⟩
    · filter_upwards [tq.eventually he.2.2.1, hl] with x hx hx'
      refine ⟨hx.1.comp hq.continuous.continuousAt, ?_⟩
      change s (d (e (q x))) = x
      rw [hx.2, hx']
    · filter_upwards [he.2.2.2, td.eventually hr] with v hv hv'
      refine ⟨hv'.1.comp hv.1, ?_⟩
      change e (q (s (d v))) = v
      rw [hv'.2, hv.2]
  · have hi : HasFDerivAt (fun x : lieCenter c => x)
        (ContinuousLinearMap.id ℂ (lieCenter c)) 0 := hasFDerivAt_id _
    apply hi.congr_of_eventuallyEq
    filter_upwards [hb, he.2.2.2] with v hv hv'
    exact (congrArg e hv).trans hv'.2
  · have eq : (fun v => c ((i.comp q) (b v))) =ᶠ[𝓝 0]
        (fun v => c (i (d v))) := by
      filter_upwards [hb] with v hv
      exact congrArg (fun x => c (i x)) hv
    exact identifiesOfDerivative c (i.comp q) b
      (hd.1.congr_of_eventuallyEq eq) (hd.2.1.congr_of_eventuallyEq eq)

end Cover

end CentralCoordinates

open CentralCoordinates

/-- The connected-center step in the proof of Li–Sheng, Lemma 3.23.

The smoothness hypotheses express the complex Lie group operations.
The subgroup Z is exactly the identity component of the center.
The first chart restricts an ambient affine coordinate to Z, and its
inverse has inclusion differential equal to the inclusion of ker dAd.
For every universal covering homomorphism, the lifted chart makes the
covering differential the identity. The composite inclusion has the
same central image, and the covering group is abelian. -/
theorem centralInclusionAndAbelianCover
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G]
    (hmul : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.1 * p.2))
    (hinv : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun g : G => g⁻¹))
    (Z : Subgroup G)
    (hZ : (Z : Set G) = connectedComponentIn (Subgroup.center G : Set G) (1 : G)) :
    let c := chartAt E (1 : G)
    ∃ (p : E →L[ℂ] lieCenter c) (d : lieCenter c → Z),
      let e : Z → lieCenter c := fun z => p (c (z : G) - c 1)
      Coordinates e d ∧ Identifies c Z.subtype d ∧
      ∀ (U : Type w) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
        [SimplyConnectedSpace U] (q : U →* Z), IsCoveringMap q →
        (∀ x y : U, x * y = y * x) ∧
        ∃ b : lieCenter c → U, Coordinates (e ∘ q) b ∧
          HasFDerivAt (e ∘ q ∘ b) (ContinuousLinearMap.id ℂ (lieCenter c)) 0 ∧
          Identifies c (Z.subtype.comp q) b := by
  have r := chartRegular hmul hinv
  obtain ⟨p, d, he, hd⟩ := centerChart r Z hZ
  refine ⟨p, d, he, hd, ?_⟩
  intro U gU tU topU scU q hq
  have comm (x y : Z) : x * y = y * x := by
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp ((centralSubset Z hZ) y.property) (x : G)
  exact liftChart Z.subtype he hd comm q hq

end NzLean.HolomorphicConnections

end
