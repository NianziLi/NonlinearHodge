import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Bases
import Mathlib.Tactic.Abel
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothOrbitLifting
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FiberKahlerDescent

/-!
Li–Sheng, arXiv:2602.13838v3, Lemma 4.20, source line 1712,
`lem:smooth_G_unitary_atlas`.

The associated vertical tangent pairs are represented by the quotient of
P × (TY ×_Y TY). Evaluation on this quotient expresses the pullback by
y ↦ [p,y]. Smoothness is tested on smooth plots in tangent coordinates.

We implement the local lifting step of Lemma 4.19 directly for the scalar
evaluations of the forms. Finite observations give a local slice by the
inverse function theorem. Second countability and connectedness then give
constancy of all the normalized evaluations on a smaller neighborhood.

The parent application is Lemma 4.21. The construction of the stabilizer
Lie subgroup and the principal reduction in that lemma remains separate.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology ContDiff Manifold

namespace NzLean.RelativelyKahlerFibrations.Atlas420

section Inverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def Regular (f : E → E) (x : E) : Prop :=
  ∃ e : E ≃L[ℝ] E, HasFDerivAt f (e : E →L[ℝ] E) x

variable [FiniteDimensional ℝ E]

private lemma regular_of_injective {f : E → E} {x : E} {L : E →L[ℝ] E}
    (hf : HasFDerivAt f L x) (hi : Function.Injective L) : Regular f x := by
  have h : Function.Injective L.toLinearMap ↔ Function.Surjective L.toLinearMap := by
    apply LinearMap.injective_iff_surjective
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, h.mp hi⟩).toContinuousLinearEquiv
  exact ⟨e, hf⟩

private lemma regular_near {f : E → E} {x : E}
    (hs : Orbit419.SmoothNear f x) (hr : Regular f x) :
    ∀ᶠ y in 𝓝 x, Regular f y := by
  unfold Orbit419.SmoothNear at hs
  obtain ⟨e, he⟩ := hr
  let k : E →L[ℝ] E := e.symm
  let D (y : E) := k.comp (fderiv ℝ f y) - ContinuousLinearMap.id ℝ E
  have hc : ContinuousAt D x := by
    have hk : ContinuousAt (fun _ : E => k) x := continuousAt_const
    exact (hk.clm_comp (hs.self_of_nhds.continuousAt_fderiv (by simp))).sub
      continuousAt_const
  have hz : D x = 0 := by
    unfold D
    rw [he.fderiv]
    apply sub_eq_zero.mpr
    ext v
    exact e.symm_apply_apply v
  have hlt : ‖D x‖ < 1 := by
    rw [hz, norm_zero]
    exact zero_lt_one
  have hsmall : ∀ᶠ y in 𝓝 x, ‖D y‖ < 1 := hc.norm.eventually (gt_mem_nhds hlt)
  filter_upwards [hs, hsmall] with y hy hd
  apply regular_of_injective (hy.differentiableAt (by simp)).hasFDerivAt
  intro a b hab
  by_contra hne
  have hD : D y (a - b) = -(a - b) := by
    change k (fderiv ℝ f y (a - b)) - (a - b) = -(a - b)
    rw [map_sub, hab, sub_self, map_zero, zero_sub]
  have hle := (D y).le_opNorm (a - b)
  rw [hD, norm_neg] at hle
  have h := mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [one_mul] at h
  exact (not_lt_of_ge hle) h

private lemma smooth_inverse {f : E → E} {x : E}
    (hs : Orbit419.SmoothNear f x) (hr : Regular f x) :
    ∃ v : E → E, v (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ v y ∧ f (v y) = y) ∧
      ∀ᶠ z in 𝓝 x, Regular f z ∧ v (f z) = z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hn := regular_near hs hr
  unfold Orbit419.SmoothNear at hs
  obtain ⟨e, he⟩ := hr
  have h : ContDiffAt ℝ ∞ f x := hs.self_of_nhds
  let j := h.toOpenPartialHomeomorph f he (by simp)
  have hy : f x ∈ j.target := h.image_mem_toOpenPartialHomeomorph_target he (by simp)
  have hi : j.symm (f x) = x := h.localInverse_apply_image he (by simp)
  have hx : x ∈ j.source := by
    have hm := j.map_target hy
    rwa [hi] at hm
  refine ⟨j.symm, hi, ?_, ?_⟩
  · have ht : Tendsto j.symm (𝓝 (f x)) (𝓝 (j.symm (f x))) :=
      j.symm.continuousAt hy
    rw [hi] at ht
    filter_upwards [j.open_target.mem_nhds hy, ht.eventually hs, ht.eventually hn]
      with y hyt hsy hry
    obtain ⟨l, hl⟩ := hry
    refine ⟨?_, j.right_inv hyt⟩
    have hd : ContDiffAt ℝ ∞ j (j.symm y) := hsy
    have hder : HasFDerivAt j (l : E →L[ℝ] E) (j.symm y) := hl
    exact j.contDiffAt_symm hyt hder hd
  · filter_upwards [hn, j.open_source.mem_nhds hx] with z hz hzs
    exact ⟨hz, j.left_inv hzs⟩

end Inverse

section Parameters

variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

private def blockMap (K : X → A → A) (p : X × A) : X × A := (p.1, K p.1 p.2)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ A]

private lemma block_regular (K : X → A → A) (x : X) (a : A)
    (h : DifferentiableAt ℝ (blockMap K) (x,a)) :
    Regular (blockMap K) (x,a) ↔ Regular (K x) a := by
  let T := fderiv ℝ (blockMap K) (x,a)
  let i := (0 : A →L[ℝ] X).prod (ContinuousLinearMap.id ℝ A)
  let R := (ContinuousLinearMap.snd ℝ X A).comp (T.comp i)
  have hT : HasFDerivAt (blockMap K) T (x,a) := h.hasFDerivAt
  have hi : HasFDerivAt (fun t : A => (x,t)) i a := by
    have hzero : HasFDerivAt (fun _ : A => x) (0 : A →L[ℝ] X) a := by
      apply hasFDerivAt_const
    exact hzero.prodMk (ContinuousLinearMap.id ℝ A).hasFDerivAt
  have hR : HasFDerivAt (K x) R a :=
    (ContinuousLinearMap.snd ℝ X A).hasFDerivAt.comp a (hT.comp a hi)
  have hp : (ContinuousLinearMap.fst ℝ X A).comp T = ContinuousLinearMap.fst ℝ X A :=
    ((ContinuousLinearMap.fst ℝ X A).hasFDerivAt.comp (x,a) hT).unique
      (ContinuousLinearMap.fst ℝ X A).hasFDerivAt
  have hfst (p : X × A) : (T p).1 = p.1 := DFunLike.congr_fun hp p
  have hpair (v : A) : T (0,v) = (0,R v) := Prod.ext (hfst (0,v)) rfl
  constructor
  · rintro ⟨e, he⟩
    have hinj : Function.Injective T := by
      rw [hT.unique he]
      exact e.injective
    apply regular_of_injective hR
    intro u v huv
    have hEq : T (0,u) = T (0,v) := by rw [hpair, hpair, huv]
    exact congrArg Prod.snd (hinj hEq)
  · rintro ⟨e, he⟩
    have hinj : Function.Injective R := by
      rw [hR.unique he]
      exact e.injective
    apply regular_of_injective hT
    intro u v huv
    have hz : T (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h₁ : (u - v).1 = 0 :=
      (hfst (u-v)).symm.trans (congrArg Prod.fst hz)
    have h₂ : (u - v).2 = 0 := by
      apply hinj
      rw [map_zero]
      change (T (0,(u-v).2)).2 = 0
      rw [← h₁]
      exact congrArg Prod.snd hz
    exact sub_eq_zero.mp (Prod.ext h₁ h₂)

/-- Solve the finite-coordinate normalization with the base point retained. -/
private lemma normalize (K : X → A → A) (x : X) (a : A)
    (L : A →L[ℝ] A) (C : A)
    (hs : Orbit419.SmoothNear (fun p : X × A => K p.1 p.2) (x,a))
    (hr : Regular (K x) a) (ha : K x a = C + L a) :
    ∃ c : X × A → A, c (x,a) = a ∧
      ∀ᶠ p in 𝓝 (x,a), ContDiffAt ℝ ∞ c p ∧ Regular (K p.1) p.2 ∧
        K p.1 (c p) = C + L p.2 ∧ (K p.1 p.2 = C + L p.2 → c p = p.2) := by
  unfold Orbit419.SmoothNear at hs
  have hg : ∀ᶠ p in 𝓝 (x,a), ContDiffAt ℝ ∞ (blockMap K) p := by
    filter_upwards [hs] with p hp
    exact contDiff_fst.contDiffAt.prodMk hp
  have hreg : Regular (blockMap K) (x,a) :=
    (block_regular K x a (hg.self_of_nhds.differentiableAt (by simp))).mpr hr
  obtain ⟨v, hv, hright, hleft⟩ := smooth_inverse hg hreg
  let J (p : X × A) := (p.1, C + L p.2)
  have hJ : ContDiff ℝ ∞ J :=
    contDiff_fst.prodMk (contDiff_const.add (L.contDiff.comp contDiff_snd))
  have he : J (x,a) = blockMap K (x,a) := Prod.ext rfl ha.symm
  have ht : Tendsto J (𝓝 (x,a)) (𝓝 (blockMap K (x,a))) := by
    rw [← he]
    exact hJ.continuous.tendsto _
  refine ⟨fun p => (v (J p)).2, ?_, ?_⟩
  · simp only [he, hv]
  · filter_upwards [hg, ht.eventually hright, hleft] with p hp hR hL
    refine ⟨?_, (block_regular K p.1 p.2 (hp.differentiableAt (by simp))).mp hL.1,
      ?_, ?_⟩
    · exact contDiff_snd.contDiffAt.comp p (hR.1.comp p hJ.contDiffAt)
    · have h₁ := congrArg Prod.fst hR.2
      have h₂ := congrArg Prod.snd hR.2
      change (v (J p)).1 = p.1 at h₁
      change K (v (J p)).1 (v (J p)).2 = C + L p.2 at h₂
      rw [h₁] at h₂
      exact h₂
    · intro hk
      have heq : blockMap K p = J p := Prod.ext rfl hk
      rw [← heq, hL.2]

end Parameters

/-- Observations of a family of real-valued evaluations and a projection
onto unused group coordinates. We construct these data starting from the
zero observation and eliminate free directions by adding scalar tests. -/
structure Gauge (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (I : Type*) where
  free : A →L[ℝ] A
  idem : ∀ v, free (free v) = free v
  read : (I → ℝ) → A
  ann : ∀ z, free (read z) = 0
  smooth : ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (Z : D → I → ℝ) (x : D),
    (∀ i, ContDiffAt ℝ ∞ (fun t => Z t i) x) →
      ContDiffAt ℝ ∞ (fun t => read (Z t)) x

section Observations

variable {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Type*}

namespace Gauge

def width (d : Gauge A I) : ℕ :=
  Module.finrank ℝ (LinearMap.range d.free.toLinearMap)

def aug (d : Gauge A I) (Z : A → I → ℝ) (t : A) : A :=
  d.read (Z t) + d.free t

private def addTest (d : Gauge A I) (i : I) (b : A →L[ℝ] ℝ) (v : A)
    (hv : d.free v = v) (hb : b v = 1) : Gauge A I where
  free := d.free - (b.comp d.free).smulRight v
  read := fun z => d.read z + (z i - b (d.read z)) • v
  idem := by
    intro x
    change d.free (d.free x - b (d.free x) • v) -
      b (d.free (d.free x - b (d.free x) • v)) • v = d.free x - b (d.free x) • v
    simp only [map_sub, map_smul, d.idem, hv, hb, smul_eq_mul, mul_one,
      sub_self, zero_smul, sub_zero]
  ann := by
    intro z
    change d.free (d.read z + (z i - b (d.read z)) • v) -
      b (d.free (d.read z + (z i - b (d.read z)) • v)) • v = 0
    simp only [map_add, map_smul, d.ann, hv, hb, zero_add,
      smul_eq_mul, mul_one, sub_self]
  smooth := by
    intro D _ _ Z x h
    have hs := d.smooth Z x h
    exact hs.add (((h i).sub (b.contDiff.contDiffAt.comp x hs)).smul contDiffAt_const)

variable [FiniteDimensional ℝ A]

private lemma drop (d : Gauge A I) (i : I) (b : A →L[ℝ] ℝ) (v : A)
    (hv : d.free v = v) (hb : b v = 1) :
    (d.addTest i b v hv hb).width < d.width := by
  unfold width
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne
  · rintro _ ⟨x, rfl⟩
    refine ⟨d.free x - b (d.free x) • v, ?_⟩
    change d.free (d.free x - b (d.free x) • v) = d.free x - b (d.free x) • v
    rw [map_sub, map_smul, d.idem, hv]
  · intro he
    have hmem : v ∈ LinearMap.range (d.addTest i b v hv hb).free.toLinearMap := by
      rw [he]
      exact ⟨v, hv⟩
    obtain ⟨x, hx⟩ := hmem
    change d.free x - b (d.free x) • v = v at hx
    have h := congrArg b hx
    rw [map_sub, map_smul, hb, smul_eq_mul, mul_one, sub_self] at h
    exact zero_ne_one h

/-- A further nonzero transverse derivative would eliminate another free
coordinate while preserving the derivative of the augmented map. -/
private lemma kernel (d : Gauge A I) (Z : A → I → ℝ) (a : A)
    (hm : ∀ q : Gauge A I, Regular (q.aug Z) a → d.width ≤ q.width)
    {e : A ≃L[ℝ] A} (he : HasFDerivAt (d.aug Z) (e : A →L[ℝ] A) a)
    (i : I) {l : A →L[ℝ] ℝ} (hi : HasFDerivAt (fun t => Z t i) l a)
    (w : A) (hw : e w = d.free w) : l w = 0 := by
  by_contra hn
  let b := l.comp (e.symm : A →L[ℝ] A)
  let v := (l w)⁻¹ • d.free w
  have hv : d.free v = v := by simp only [v, map_smul, d.idem]
  have hb : b v = 1 := by
    change l (e.symm ((l w)⁻¹ • d.free w)) = 1
    rw [← hw, map_smul, e.symm_apply_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  let q := d.addTest i b v hv hb
  have hbe : b.comp (e : A →L[ℝ] A) = l := by
    ext t
    exact congrArg l (e.symm_apply_apply t)
  have hzero : HasFDerivAt (fun t => Z t i - b (d.aug Z t)) (0 : A →L[ℝ] ℝ) a := by
    have h := hi.sub (b.hasFDerivAt.comp a he)
    rw [hbe, sub_self] at h
    exact h
  let m : ℝ →L[ℝ] A := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hterm : HasFDerivAt (fun t => (Z t i - b (d.aug Z t)) • v)
      (0 : A →L[ℝ] A) a := by
    have h := m.hasFDerivAt.comp a hzero
    have hz : m.comp (0 : A →L[ℝ] ℝ) = 0 := by
      ext t
      exact map_zero m
    rw [hz] at h
    exact h
  have hq : HasFDerivAt (q.aug Z) (e : A →L[ℝ] A) a := by
    have hfun : q.aug Z = fun t => d.aug Z t + (Z t i - b (d.aug Z t)) • v := by
      funext t
      change d.read (Z t) + (Z t i - b (d.read (Z t))) • v +
        (d.free t - b (d.free t) • v) =
          d.read (Z t) + d.free t + (Z t i - b (d.read (Z t) + d.free t)) • v
      rw [map_add]
      simp only [sub_smul, add_smul]
      abel
    rw [hfun]
    have h := he.add hterm
    rw [add_zero] at h
    exact h
  exact (not_lt_of_ge (hm q ⟨e, hq⟩)) (d.drop i b v hv hb)

private lemma flat (d : Gauge A I) (Z : A → I → ℝ) (θ : A → A)
    (x : A) (i : I) (C : A)
    (hm : ∀ q : Gauge A I, Regular (q.aug Z) (θ x) → d.width ≤ q.width)
    (hr : Regular (d.aug Z) (θ x)) (ht : DifferentiableAt ℝ θ x)
    (hi : DifferentiableAt ℝ (fun t => Z t i) (θ x))
    (hc : (fun t => d.read (Z (θ t))) =ᶠ[𝓝 x] fun _ => C) :
    HasFDerivAt (fun t => Z (θ t) i) (0 : A →L[ℝ] ℝ) x := by
  obtain ⟨e, he⟩ := hr
  have hread : HasFDerivAt (fun t => d.read (Z t))
      ((e : A →L[ℝ] A) - d.free) (θ x) := by
    have h : HasFDerivAt (fun t => d.read (Z t) + d.free t - d.free t)
        ((e : A →L[ℝ] A) - d.free) (θ x) := he.sub d.free.hasFDerivAt
    simpa only [add_sub_cancel_right] using h
  have hconst : HasFDerivAt (fun _ : A => C) (0 : A →L[ℝ] A) x := by
    apply hasFDerivAt_const
  have hzero := (hread.comp x ht.hasFDerivAt).unique (hconst.congr_of_eventuallyEq hc)
  have hcomp : (fderiv ℝ (fun t => Z t i) (θ x)).comp (fderiv ℝ θ x) = 0 := by
    ext w
    apply d.kernel Z (θ x) hm he i hi.hasFDerivAt (fderiv ℝ θ x w)
    exact sub_eq_zero.mp (DFunLike.congr_fun hzero w)
  have h := hi.hasFDerivAt.comp x ht.hasFDerivAt
  rw [hcomp] at h
  exact h

end Gauge

private lemma thicken {D : Type*} [TopologicalSpace D] {x : D} {p : D → Prop}
    (h : ∀ᶠ y in 𝓝 x, p y) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, p z := by
  have hx : x ∈ interior {y | p y} := mem_interior_iff_mem_nhds.mpr h
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  exact mem_interior_iff_mem_nhds.mp hy

private lemma fixed_near (f : A → I → ℝ) (x : A)
    (h : ∀ᶠ y in 𝓝 x, ∀ i, HasFDerivAt (fun t => f t i) (0 : A →L[ℝ] ℝ) y) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  funext i
  have hd : ∀ t ∈ Metric.ball x r, DifferentiableAt ℝ (fun u => f u i) t :=
    fun t ht => (hb ht i).differentiableAt
  have hnorm : ∀ t ∈ Metric.ball x r, ‖fderiv ℝ (fun u => f u i) t‖ ≤ (0 : ℝ) := by
    intro t ht
    rw [(hb ht i).fderiv, norm_zero]
  have he := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hd hnorm
    (Metric.mem_ball_self hr) hy
  rw [zero_mul] at he
  have hEq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  exact hEq

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ X]

/-- After normalization the fiber of the selected observations is locally
a single value of the whole family of evaluations. -/
private lemma slice (d : Gauge A I) (Z : X → A → I → ℝ) (o : X) (a : A)
    (V : Set A) (hV : V ∈ 𝓝 a)
    (hs : ∀ᶠ p in 𝓝 (o,a), ∀ i,
      ContDiffAt ℝ ∞ (fun z : X × A => Z z.1 z.2 i) p)
    (hr : Regular (d.aug (Z o)) a)
    (hm : ∀ x, ∀ t ∈ V, ∀ q : Gauge A I,
      Regular (q.aug (Z x)) t → d.width ≤ q.width) :
    ∃ r : X → A, ∀ᶠ x in 𝓝 o,
      ContDiffAt ℝ ∞ r x ∧ r x ∈ V ∧ d.read (Z x (r x)) = d.read (Z o a) ∧
      ∀ᶠ t in 𝓝 (r x), d.read (Z x t) = d.read (Z o a) → Z x t = Z x (r x) := by
  let K (x : X) := d.aug (Z x)
  let C := d.read (Z o a)
  have hk : Orbit419.SmoothNear (fun p : X × A => K p.1 p.2) (o,a) := by
    unfold Orbit419.SmoothNear
    filter_upwards [hs] with p hp
    exact (d.smooth (fun z : X × A => Z z.1 z.2) p hp).add
      (d.free.contDiff.contDiffAt.comp p contDiff_snd.contDiffAt)
  obtain ⟨c, hc, hn⟩ := normalize K o a d.free C hk hr rfl
  have hread : ∀ᶠ p in 𝓝 (o,a), d.read (Z p.1 (c p)) = C := by
    filter_upwards [hn] with p hp
    have h : d.read (Z p.1 (c p)) + d.free (c p) = C + d.free p.2 := hp.2.2.1
    have hl := congrArg d.free h
    simp only [C, map_add, d.ann, d.idem, zero_add] at hl
    rw [hl] at h
    exact add_right_cancel h
  have hleft : ∀ᶠ p in 𝓝 (o,a), d.read (Z p.1 p.2) = C → c p = p.2 := by
    filter_upwards [hn] with p hp
    intro h
    apply hp.2.2.2
    change d.read (Z p.1 p.2) + d.free p.2 = C + d.free p.2
    rw [h]
  have ht : Tendsto c (𝓝 (o,a)) (𝓝 a) := by
    simpa only [hc] using hn.self_of_nhds.1.continuousAt.tendsto
  have hcv : ∀ᶠ p in 𝓝 (o,a), c p ∈ V := ht hV
  have hmove : Tendsto (fun p : X × A => (p.1,c p)) (𝓝 (o,a)) (𝓝 (o,a)) := by
    have h : ContDiffAt ℝ ∞ (fun p : X × A => (p.1,c p)) (o,a) :=
      contDiff_fst.contDiffAt.prodMk hn.self_of_nhds.1
    simpa only [hc] using h.continuousAt.tendsto
  have hflat : ∀ᶠ p in 𝓝 (o,a), ∀ i,
      HasFDerivAt (fun w : A => Z p.1 (c (p.1,w)) i) (0 : A →L[ℝ] ℝ) p.2 := by
    filter_upwards [hn, hcv, hmove.eventually hs, hmove.eventually hn, thicken hread]
      with p hp hpV hpS hpN hpR
    intro i
    let j (t : A) := (p.1,t)
    let θ (t : A) := c (j t)
    have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
    have hθ : DifferentiableAt ℝ θ p.2 :=
      (hp.1.comp p.2 hj.contDiffAt).differentiableAt (by simp)
    have hi : DifferentiableAt ℝ (fun t => Z p.1 t i) (θ p.2) :=
      ((hpS i).comp (θ p.2) hj.contDiffAt).differentiableAt (by simp)
    have hf : (fun t => d.read (Z p.1 (θ t))) =ᶠ[𝓝 p.2] fun _ => C :=
      (hj.continuous.tendsto p.2).eventually hpR
    exact d.flat (Z p.1) θ p.2 i C (hm p.1 (θ p.2) hpV) hpN.2.1 hθ hi hf
  let r (x : X) := c (x,a)
  have hj : ContDiff ℝ ∞ (fun x : X => (x,a)) := contDiff_id.prodMk contDiff_const
  have hcr : ∀ᶠ x in 𝓝 o, ContDiffAt ℝ ∞ r x := by
    filter_upwards [(hj.continuous.tendsto o).eventually hn] with x hx
    exact hx.1.comp x hj.contDiffAt
  have hpair : Tendsto (fun x : X => (x,r x)) (𝓝 o) (𝓝 (o,a)) := by
    have h : ContDiffAt ℝ ∞ (fun x : X => (x,r x)) o :=
      contDiff_id.contDiffAt.prodMk hcr.self_of_nhds
    simpa only [r, hc] using h.continuousAt.tendsto
  refine ⟨r, ?_⟩
  filter_upwards [hcr, (hj.continuous.tendsto o).eventually hcv,
    (hj.continuous.tendsto o).eventually hread, hpair.eventually (thicken hleft),
    hpair.eventually (thicken hflat)] with x hx hxV hxR hxL hxD
  refine ⟨hx, hxV, hxR, ?_⟩
  have hi : ContDiff ℝ ∞ (fun t : A => (x,t)) := contDiff_const.prodMk contDiff_id
  have hl : ∀ᶠ t in 𝓝 (r x), d.read (Z x t) = C → c (x,t) = t :=
    (hi.continuous.tendsto (r x)).eventually hxL
  have hd : ∀ᶠ t in 𝓝 (r x), ∀ i,
      HasFDerivAt (fun w : A => Z x (c (x,w)) i) (0 : A →L[ℝ] ℝ) t :=
    (hi.continuous.tendsto (r x)).eventually hxD
  have hfix := fixed_near (fun t : A => Z x (c (x,t))) (r x) hd
  filter_upwards [hl, hfix] with t ht he
  intro h
  change Z x (c (x,t)) = Z x (c (x,r x)) at he
  rw [ht h, hl.self_of_nhds hxR] at he
  exact he

end Observations

section Orbit

variable {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : Type*} [Group G] [TopologicalSpace G] {I : Type*}

private def Feasible (F : G → I → ℝ) (c : OpenPartialHomeomorph G A)
    (d : Gauge A I) : Prop :=
  ∃ b : G, ∃ a ∈ c.target, Regular (d.aug (fun t => F (b * c.symm t))) a

private lemma least_gauge (F : G → I → ℝ) (c : OpenPartialHomeomorph G A)
    (hc : c.target.Nonempty) :
    ∃ d : Gauge A I, Feasible F c d ∧
      ∀ q : Gauge A I, Feasible F c q → d.width ≤ q.width := by
  classical
  let d₀ : Gauge A I :=
    { free := ContinuousLinearMap.id ℝ A
      idem := fun _ => rfl
      read := fun _ => 0
      ann := fun _ => rfl
      smooth := by
        intro D _ _ Z a h
        exact contDiffAt_const }
  let P : ℕ → Prop := fun n => ∃ d : Gauge A I, Feasible F c d ∧ d.width = n
  have hex : ∃ n, P n := by
    obtain ⟨a, ha⟩ := hc
    refine ⟨d₀.width, d₀, ?_, rfl⟩
    refine ⟨1, a, ha, ContinuousLinearEquiv.refl ℝ A, ?_⟩
    change HasFDerivAt (fun t : A => (0 : A) + t) (ContinuousLinearMap.id ℝ A) a
    simp only [zero_add]
    exact (ContinuousLinearMap.id ℝ A).hasFDerivAt
  obtain ⟨d, hd, hw⟩ := Nat.find_spec hex
  refine ⟨d, hd, ?_⟩
  intro q hq
  rw [hw]
  exact Nat.find_min' hex (show P q.width from ⟨q, hq, rfl⟩)

/-- A locally fixed value on a subset is determined by one member of
a countable topological basis meeting that subset. -/
private lemma countable_values [SecondCountableTopology G]
    (F : G → I → ℝ) (B : Set G) :
    ∃ T : Set (I → ℝ), T.Countable ∧
      ∀ g ∈ B, (∀ᶠ h in 𝓝 g, h ∈ B → F h = F g) → F g ∈ T := by
  classical
  have ex (U : Set G) : ∃ g : G, (∃ h : G, h ∈ U ∧ h ∈ B) → g ∈ U ∧ g ∈ B := by
    by_cases h : ∃ g : G, g ∈ U ∧ g ∈ B
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun he => (h he).elim⟩
  let pick (U : Set G) := Classical.choose (ex U)
  have hc : (countableBasis G).Countable := countable_countableBasis G
  have hb : IsTopologicalBasis (countableBasis G) := isBasis_countableBasis G
  refine ⟨(fun U => F (pick U)) '' countableBasis G, hc.image _, ?_⟩
  intro g hg hloc
  obtain ⟨U, hU, hgU, hsub⟩ := hb.mem_nhds_iff.mp
    (show {h | h ∈ B → F h = F g} ∈ 𝓝 g from hloc)
  have hp : pick U ∈ U ∧ pick U ∈ B := Classical.choose_spec (ex U) ⟨g, hgU, hg⟩
  exact ⟨U, hU, (show pick U ∈ B → F (pick U) = F g from hsub hp.1) hp.2⟩

private lemma connected_eq {D : Type*} [TopologicalSpace D] {s : Set D} {f : D → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (hc : (f '' s).Countable)
    {x y : D} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hn (u v : D) (hu : u ∈ s) (hv : v ∈ s) : ¬ f u < f v := by
    intro h
    have hsub : Icc (f u) (f v) ⊆ f '' s := hs.intermediate_value hu hv hf
    have hz := (hc.mono hsub).measure_zero (volume : Measure ℝ)
    rw [Real.volume_Icc] at hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))) hz
  exact le_antisymm (le_of_not_gt (hn y x hy hx)) (le_of_not_gt (hn x y hx hy))

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] [SecondCountableTopology G]

/-- Orbit lifting for evaluations of a family in moving frames. The
translate identity will follow from the associated-bundle relation. -/
private theorem lift_evaluations (H : X → G → I → ℝ) (o : X)
    (c : OpenPartialHomeomorph G A) (hc : c.target.Nonempty)
    (hmul : ∀ u : G, Continuous (fun g : G => u * g))
    (horb : ∀ x, ∃ u : G, ∀ k, H x k = H o (u * k))
    (hs : ∀ᶠ x in 𝓝 o, ∀ b : G, ∀ a ∈ c.target, ∀ i : I,
      ContDiffAt ℝ ∞ (fun p : X × A => H p.1 (b * c.symm p.2) i) (x,a)) :
    ∃ (b : G) (r : X → A) (z : I → ℝ), ∀ᶠ x in 𝓝 o,
      ContDiffAt ℝ ∞ r x ∧ r x ∈ c.target ∧ H x (b * c.symm (r x)) = z := by
  let F := H o
  obtain ⟨d, ⟨b, a, ha, hreg⟩, hmin⟩ := least_gauge F c hc
  let Z (x : X) (t : A) := H x (b * c.symm t)
  have common (x : X) : ∃ u : G, ∀ t, Z x t = F (u * c.symm t) := by
    obtain ⟨g, hg⟩ := horb x
    refine ⟨g * b, ?_⟩
    intro t
    rw [mul_assoc]
    exact hg _
  have hsm : ∀ᶠ p in 𝓝 (o,a), ∀ i,
      ContDiffAt ℝ ∞ (fun z : X × A => Z z.1 z.2 i) p := by
    have h₁ : Tendsto (@Prod.fst X A) (𝓝 (o,a)) (𝓝 o) := continuous_fst.tendsto _
    have h₂ : Tendsto (@Prod.snd X A) (𝓝 (o,a)) (𝓝 a) := continuous_snd.tendsto _
    filter_upwards [h₁.eventually hs, h₂ (c.open_target.mem_nhds ha)] with p hp ht
    exact hp b p.2 ht
  have hm : ∀ x, ∀ t ∈ c.target, ∀ q : Gauge A I,
      Regular (q.aug (Z x)) t → d.width ≤ q.width := by
    intro x t ht q hq
    obtain ⟨u, hu⟩ := common x
    have he : Z x = fun w => F (u * c.symm w) := funext hu
    rw [he] at hq
    exact hmin q ⟨u, t, ht, hq⟩
  obtain ⟨r, hr⟩ := slice d Z o a c.target (c.open_target.mem_nhds ha) hsm hreg hm
  let B : Set G := {g | d.read (F g) = d.read (Z o a)}
  obtain ⟨T, hT, hcapture⟩ := countable_values F B
  have hnear : ∀ᶠ x in 𝓝 o, ContDiffAt ℝ ∞ r x ∧ r x ∈ c.target ∧
      Z x (r x) ∈ T ∧ ∀ i, ContinuousAt (fun y => Z y (r y) i) x := by
    filter_upwards [hr, hs] with x hx hxS
    obtain ⟨hxr, hxt, hxc, hxl⟩ := hx
    refine ⟨hxr, hxt, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := common x
      let q := u * c.symm (r x)
      rw [hu (r x)]
      apply hcapture q
      · change d.read (F (u * c.symm (r x))) = d.read (Z o a)
        rw [← hu]
        exact hxc
      · let m (g : G) := u⁻¹ * g
        have hmq : m q = c.symm (r x) := inv_mul_cancel_left u _
        have hmc : Continuous m := hmul u⁻¹
        have hsrc : m q ∈ c.source := by
          rw [hmq]
          exact c.map_target hxt
        have he : c (m q) = r x := by rw [hmq, c.right_inv hxt]
        have ht : Tendsto (fun g => c (m g)) (𝓝 q) (𝓝 (r x)) := by
          rw [← he]
          exact (c.continuousAt hsrc).tendsto.comp (hmc.tendsto q)
        filter_upwards [(hmc.tendsto q) (c.open_source.mem_nhds hsrc), ht.eventually hxl]
          with g hgsrc hgl
        intro hg
        have hfg : Z x (c (m g)) = F g := by
          rw [hu, c.left_inv hgsrc]
          exact congrArg F (mul_inv_cancel_left u g)
        have hval : d.read (Z x (c (m g))) = d.read (Z o a) := by
          rw [hfg]
          exact hg
        exact hfg.symm.trans ((hgl hval).trans (hu (r x)))
    · intro i
      have h : ContDiffAt ℝ ∞ (fun p : X × A => Z p.1 p.2 i) (x,r x) :=
        hxS b (r x) hxt i
      exact (h.comp x (contDiff_id.contDiffAt.prodMk hxr)).continuousAt
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨b, r, Z o (r o), ?_⟩
  filter_upwards [Metric.ball_mem_nhds o hε] with x hx
  refine ⟨(hsub hx).1, (hsub hx).2.1, ?_⟩
  funext i
  let f (y : X) := Z y (r y) i
  have hf : ContinuousOn f (Metric.ball o ε) :=
    fun y hy => ((hsub hy).2.2.2 i).continuousWithinAt
  have hcount : (f '' Metric.ball o ε).Countable := by
    apply (hT.image (fun z : I → ℝ => z i)).mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨Z y (r y), (hsub hy).2.2.1, rfl⟩
  exact connected_eq (convex_ball o ε).isPreconnected hf hcount hx (Metric.mem_ball_self hε)

end Orbit

/-- A smooth principal right bundle. The local sections and their smooth
inverse coordinates describe the principal trivializations. -/
structure Principal (A X V : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G S P : Type*) [Group G] [TopologicalSpace G] [ChartedSpace A G]
    [TopologicalSpace S] [ChartedSpace X S] [TopologicalSpace P] [ChartedSpace V P] where
  base : P → S
  right : P → G → P
  right_one : ∀ p, right p 1 = p
  right_mul : ∀ p g h, right (right p g) h = right p (g * h)
  base_right : ∀ p g, base (right p g) = base p
  torsor : ∀ p q, base p = base q → ∃! g : G, right p g = q
  smoothBase : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,X) ∞ base
  smoothRight : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,V) 𝓘(ℝ,A)) 𝓘(ℝ,V) ∞
    (fun z : P × G => right z.1 z.2)
  trivializations : ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
    ∃ σ : S → P, ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ U ∧
      (∀ t ∈ U, base (σ t) = t) ∧
      ∃ k : P → G, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ k (base ⁻¹' U) ∧
        ∀ p, base p ∈ U → right (σ (base p)) (k p) = p

section Frames

variable {A X V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G S P : Type*} [Group G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace S] [ChartedSpace X S] [TopologicalSpace P] [ChartedSpace V P]

private lemma act_at (B : Principal A X V G S P) {D : Type*} {W : Type}
    [TopologicalSpace D] [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W D]
    {p : D → P} {g : D → G} {x : D}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ p x)
    (hg : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,A) ∞ g x) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (fun t => B.right (p t) (g t)) x :=
  (B.smoothRight (p x,g x)).comp x (hp.prodMk hg)

variable [LieGroup 𝓘(ℝ,A) ∞ G]

private lemma group_chart_at (b : G) {D : Type*} {W : Type}
    [TopologicalSpace D] [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W D]
    {r : D → A} {x : D} (hr : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,A) ∞ r x)
    (hx : r x ∈ (chartAt A (1 : G)).target) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,A) ∞
      (fun t => b * (chartAt A (1 : G)).symm (r t)) x := by
  have hchart : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (chartAt A (1 : G)).symm
      (chartAt A (1 : G)).target := by
    apply contMDiffOn_chart_symm
  have he : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (chartAt A (1 : G)).symm (r x) :=
    hchart.contMDiffAt ((chartAt A (1 : G)).open_target.mem_nhds hx)
  have hb : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,A) ∞ (fun _ : D => b) x := contMDiffAt_const
  exact hb.mul (he.comp x hr)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ A]
  [SecondCountableTopology G] [IsManifold 𝓘(ℝ,X) ∞ S]

/-- Apply the lifting argument in an initial principal trivialization and
return the resulting smooth moving frame to the base manifold. -/
private theorem local_frame {I : Type*} (B : Principal A X V G S P) (f : P → I → ℝ)
    (hs : ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
      (p : D → P) (x : D), ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ p x →
        ∀ i, ContDiffAt ℝ ∞ (fun t => f (p t) i) x)
    (horb : ∀ p q : P, ∃ g : G, ∀ k, f (B.right p k) = f (B.right q (g * k)))
    (s : S) :
    ∃ σ : S → P, ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ t ∧
      B.base (σ t) = t ∧ f (σ t) = f (σ s) := by
  obtain ⟨U, hU, hsU, σ, hσ, hbase, _⟩ := B.trivializations s
  let e := chartAt X s
  let c := chartAt A (1 : G)
  let o := e s
  have hsrc : s ∈ e.source := mem_chart_source X s
  have htgt : o ∈ e.target := e.map_source hsrc
  have hchart : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ e e.source := by
    apply contMDiffOn_chart
  have hinvchart : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ e.symm e.target := by
    apply contMDiffOn_chart_symm
  have hi : Tendsto e.symm (𝓝 o) (𝓝 s) := by
    have h := (e.symm.continuousAt htgt).tendsto
    have he : e.symm o = s := e.left_inv hsrc
    rw [he] at h
    exact h
  let H (x : X) (g : G) := f (B.right (σ (e.symm x)) g)
  have hsm : ∀ᶠ x in 𝓝 o, ∀ b : G, ∀ a ∈ c.target, ∀ i : I,
      ContDiffAt ℝ ∞ (fun p : X × A => H p.1 (b * c.symm p.2) i) (x,a) := by
    filter_upwards [e.open_target.mem_nhds htgt, hi (hU.mem_nhds hsU)] with x hx hxU
    intro b a ha
    refine hs (X × A) (fun p => B.right (σ (e.symm p.1)) (b * c.symm p.2)) (x,a) ?_
    have he : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ e.symm x :=
      hinvchart.contMDiffAt (e.open_target.mem_nhds hx)
    have hσx : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ (e.symm x) :=
      (hσ _ hxU).contMDiffAt (hU.mem_nhds hxU)
    have h₁ : ContMDiffAt 𝓘(ℝ,X × A) 𝓘(ℝ,X) ∞ (fun p : X × A => p.1) (x,a) :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ,X × A) 𝓘(ℝ,A) ∞ (fun p : X × A => p.2) (x,a) :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
    exact act_at B (hσx.comp (x,a) (he.comp (x,a) h₁)) (group_chart_at b h₂ ha)
  have hm (u : G) : Continuous (fun g : G => u * g) := by
    have h₁ : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (fun _ : G => u) := contMDiff_const
    have h₂ : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (@id G) := contMDiff_id
    exact (h₁.mul h₂).continuous
  have ho : ∀ x, ∃ u : G, ∀ k, H x k = H o (u * k) :=
    fun x => horb (σ (e.symm x)) (σ (e.symm o))
  have hc : c.target.Nonempty := ⟨c 1, c.map_source (mem_chart_source A (1 : G))⟩
  obtain ⟨b, r, z, hn⟩ := lift_evaluations H o c hc hm ho hsm
  let τ (t : S) := B.right (σ t) (b * c.symm (r (e t)))
  have hτ : ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ τ t ∧
      B.base (τ t) = t ∧ f (τ t) = z := by
    filter_upwards [hU.mem_nhds hsU, e.open_source.mem_nhds hsrc,
      (e.continuousAt hsrc).eventually hn] with t ht hte htr
    refine ⟨?_, (B.base_right _ _).trans (hbase t ht), ?_⟩
    · have hσt := (hσ t ht).contMDiffAt (hU.mem_nhds ht)
      have he : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ e t :=
        hchart.contMDiffAt (e.open_source.mem_nhds hte)
      have hrt : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,A) ∞ r (e t) :=
        contMDiffAt_iff_contDiffAt.mpr htr.1
      exact act_at B hσt (group_chart_at b (hrt.comp t he) htr.2.1)
    · have h := htr.2.2
      change f (B.right (σ (e.symm (e t))) (b * c.symm (r (e t)))) = z at h
      rw [e.left_inv hte] at h
      exact h
  refine ⟨τ, ?_⟩
  filter_upwards [hτ] with t ht
  exact ⟨ht.1, ht.2.1, ht.2.2.trans hτ.self_of_nhds.2.2.symm⟩

end Frames

open NonlinearHodge.PaperGeometry

universe u

/-- Two tangent vectors based at the same point of the model fiber. -/
abbrev Directions (Y : ComplexManifold.{u}) :=
  Σ y : Y.carrier, TangentSpace 𝓘(ℂ,Y.model) y × TangentSpace 𝓘(ℂ,Y.model) y

/-- The diagonal tangent map of a fiber automorphism. Its complex derivative
also acts on the underlying real tangent space. -/
def push (Y : ComplexManifold.{u}) (f : Y.carrier → Y.carrier)
    (t : Directions Y) : Directions Y :=
  ⟨f t.1, mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f t.1 t.2.1,
    mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f t.1 t.2.2⟩

private lemma push_cancel {G : Type*} [Group G] (Y : ComplexManifold.{u})
    [MulAction G Y.carrier]
    (h : ∀ g : G, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun y : Y.carrier => g • y)) (g : G) (t : Directions Y) :
    push Y (fun y => g⁻¹ • y) (push Y (fun y => g • y) t) = t := by
  have he : (fun y : Y.carrier => g⁻¹ • y) ∘ (fun y : Y.carrier => g • y) = id :=
    funext fun y => inv_smul_smul g y
  have hc : push Y (fun y => g⁻¹ • y) (push Y (fun y => g • y) t) =
      push Y ((fun y : Y.carrier => g⁻¹ • y) ∘ (fun y : Y.carrier => g • y)) t := by
    unfold push
    rw [mfderiv_comp t.1 (h g⁻¹ (g • t.1)) (h g t.1)] <;> rfl
  rw [hc, he]
  rcases t with ⟨y, v, w⟩
  unfold push
  rw [mfderiv_id] <;> rfl

/-- Tangent coordinates for a pair in a holomorphic chart. -/
def chartPair (Y : ComplexManifold.{u}) (b : Y.carrier) (t : Directions Y) :
    Y.model × Y.model × Y.model :=
  let e := chartAt Y.model b
  let L := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e t.1
  (e t.1, L t.2.1, L t.2.2)

/-- Evaluation of the form on coordinate tangent vectors. -/
def coefficient (Y : ComplexManifold.{u}) (wY : Directions Y → ℝ) (b : Y.carrier)
    (z v w : Y.model) : ℝ :=
  let e := (chartAt Y.model b).symm
  let L := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e z
  wY ⟨e z, L v, L w⟩

/-- Smooth real alternating bilinear forms of type (1,1), positive on
(v,Iv), with vanishing exterior derivative in every holomorphic chart. -/
def Kahler (Y : ComplexManifold.{u}) (wY : Directions Y → ℝ) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ∀ (b : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model b).target →
    let W := coefficient Y wY b
    (∀ v w : Y.model, ContDiffAt ℝ ∞ (fun x => W x v w) z) ∧
    (∀ v w u : Y.model, W z (v+w) u = W z v u + W z w u) ∧
    (∀ (r : ℝ) (v w : Y.model), W z (r • v) w = r * W z v w) ∧
    (∀ v w : Y.model, W z v w = -W z w v) ∧
    (∀ v w : Y.model, W z (Complex.I • v) (Complex.I • w) = W z v w) ∧
    (∀ v : Y.model, v ≠ 0 → 0 < W z v (Complex.I • v)) ∧
    ∀ u v w : Y.model,
      fderiv ℝ (fun x => W x v w) z u + fderiv ℝ (fun x => W x w u) z v +
        fderiv ℝ (fun x => W x u v) z w = 0

/-- Smooth action by holomorphic automorphisms of the fiber. -/
def ByAutomorphisms (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace A G]
    (Y : ComplexManifold.{u}) [MulAction G Y.carrier] : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ContMDiff (ModelWithCorners.prod 𝓘(ℝ,A) 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
      (fun z : G × Y.carrier => z.1 • z.2) ∧
    ∀ g : G, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (fun y : Y.carrier => g • y)

section Associated

variable {A X V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G S P : Type*} [Group G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace S] [ChartedSpace X S] [TopologicalSpace P] [ChartedSpace V P]

/-- Associated-bundle relation on pairs of vertical tangent vectors.
Its generators express [pg,y] = [p,gy] and the two tangent maps. -/
def PairRel (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (x y : P × Directions Y) : Prop :=
  ∃ (p : P) (g : G) (t : Directions Y),
    x = (B.right p g,t) ∧ y = (p,push Y (fun z => g • z) t)

/-- Pairs of vertical tangent vectors at a common associated-bundle point. -/
abbrev VerticalPairs (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] := Quot (PairRel B Y)

/-- Pullback by the inverse fiber chart φₚ(y) = [p,y]. -/
def pull (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (wX : VerticalPairs B Y → ℝ) (p : P)
    (t : Directions Y) : ℝ := wX (Quot.mk (PairRel B Y) (p,t))

/-- The identity φₚ𝗀 = φₚ ∘ g gives the pullback transformation law. -/
private lemma pull_right (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (wX : VerticalPairs B Y → ℝ) (p : P) (g : G)
    (t : Directions Y) :
    pull B Y wX (B.right p g) t = pull B Y wX p (push Y (fun y => g • y) t) := by
  unfold pull
  apply congrArg wX
  apply Quot.sound
  exact ⟨p, g, t, rfl, rfl⟩

private lemma shift_equal (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (wX : VerticalPairs B Y → ℝ) {p q : P}
    (h : pull B Y wX p = pull B Y wX q) (g : G) :
    pull B Y wX (B.right p g) = pull B Y wX (B.right q g) := by
  funext t
  rw [pull_right, pull_right, h]

/-- Fiberwise Kähler forms with jointly smooth evaluation in principal
frames. The tangent pair may vary along any finite-dimensional smooth plot.
The chart test includes continuity of its base point. -/
def SmoothFiberKahler (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (wX : VerticalPairs B Y → ℝ) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  (∀ p : P, Kahler Y (pull B Y wX p)) ∧
  ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (p : D → P) (v : D → Directions Y) (x : D),
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ p x → ContinuousAt (fun t => (v t).1) x →
    (∀ b : Y.carrier, (v x).1 ∈ (chartAt Y.model b).source →
      ContDiffAt ℝ ∞ (fun t => chartPair Y b (v t)) x) →
    ContDiffAt ℝ ∞ (fun t => pull B Y wX (p t) (v t)) x

/-- The left action on forms is g • η = (g⁻¹)*η. The orbit condition is
required in every principal frame over every point of the base. -/
def Modeled (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (wY : Directions Y → ℝ) (wX : VerticalPairs B Y → ℝ) : Prop :=
  ∀ p : P, ∃ g : G, ∀ t : Directions Y,
    pull B Y wX p t = wY (push Y (fun y => g⁻¹ • y) t)

/-- An open cover by principal sections whose inverse fiber charts pull the
prescribed fiberwise form back to the model form. -/
def UnitaryAtlas (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (wY : Directions Y → ℝ) (wX : VerticalPairs B Y → ℝ) : Prop :=
  ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
    ∃ σ : S → P, ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ U ∧
      ∀ t ∈ U, B.base (σ t) = t ∧ pull B Y wX (σ t) = wY

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
  [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ,A) ∞ G]
  [IsManifold 𝓘(ℝ,X) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ P]

/-- Li–Sheng, Lemma 4.20. The orbit condition is equivalent to a unitary
atlas induced by smooth local sections of the given principal bundle. -/
theorem smoothGUnitaryAtlas (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier] (hact : ByAutomorphisms A G Y)
    (wY : Directions Y → ℝ) (_hY : Kahler Y wY)
    (wX : VerticalPairs B Y → ℝ) (hX : SmoothFiberKahler B Y wX) :
    Modeled B Y wY wX ↔ UnitaryAtlas B Y wY wX := by
  constructor
  · intro hm
    -- Correct a frame over an individual point by its orbit element.
    have normalized (p : P) : ∃ g : G, pull B Y wX (B.right p g) = wY := by
      obtain ⟨g, hg⟩ := hm p
      refine ⟨g, ?_⟩
      funext t
      rw [pull_right, hg, push_cancel Y hact.2 g t]
    -- Two normalized frames have identical evaluations after every
    -- simultaneous right translation.
    have horb (p q : P) : ∃ u : G, ∀ k,
        pull B Y wX (B.right p k) = pull B Y wX (B.right q (u * k)) := by
      obtain ⟨g, hg⟩ := normalized p
      obtain ⟨h, hh⟩ := normalized q
      refine ⟨h * g⁻¹, ?_⟩
      intro k
      have he := shift_equal B Y wX (hg.trans hh.symm) (g⁻¹ * k)
      rw [B.right_mul, B.right_mul, mul_inv_cancel_left, ← mul_assoc] at he
      exact he
    -- Joint smoothness supplies smooth scalar evaluations along every
    -- moving frame, by taking the tangent pair to be fixed.
    have heval : ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
        [FiniteDimensional ℝ D] (p : D → P) (x : D),
        ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ p x →
          ∀ i, ContDiffAt ℝ ∞ (fun t => pull B Y wX (p t) i) x := by
      letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
      intro D _ _ _ p x hp i
      exact hX.2 D p (fun _ => i) x hp continuousAt_const (fun _ _ => contDiffAt_const)
    intro s
    obtain ⟨σ, hσ⟩ := local_frame B (pull B Y wX) heval horb s
    -- The fixed adjustment at the center can be made after the smooth
    -- moving correction obtained from the local slice.
    obtain ⟨k, hk⟩ := normalized (σ s)
    let τ (t : S) := B.right (σ t) k
    have hτ : ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ τ t ∧
        B.base (τ t) = t ∧ pull B Y wX (τ t) = wY := by
      filter_upwards [hσ] with t ht
      have hc : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,A) ∞ (fun _ : S => k) t := contMDiffAt_const
      exact ⟨act_at B ht.1 hc, (B.base_right (σ t) k).trans ht.2.1,
        (shift_equal B Y wX ht.2.2 k).trans hk⟩
    obtain ⟨U, hsub, hopen, hs⟩ := mem_nhds_iff.mp hτ
    refine ⟨U, hopen, hs, τ, ?_, ?_⟩
    · intro t ht
      exact (hsub ht).1.contMDiffWithinAt
    · intro t ht
      exact (hsub ht).2
  · intro ha p
    -- Every other frame in the same fiber differs from the unitary one
    -- by a unique right translation, whose pullback lies in the orbit.
    obtain ⟨U, _, hs, σ, _, hσ⟩ := ha (B.base p)
    obtain ⟨hbase, hunit⟩ := hσ _ hs
    obtain ⟨g, hg, _⟩ := B.torsor (σ (B.base p)) p hbase
    refine ⟨g⁻¹, ?_⟩
    intro t
    rw [← hg, pull_right, hunit, inv_inv]

end Associated

end NzLean.RelativelyKahlerFibrations.Atlas420

end
