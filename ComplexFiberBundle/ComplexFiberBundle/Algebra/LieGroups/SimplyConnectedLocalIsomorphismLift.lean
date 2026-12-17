import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace NzLean.HolomorphicConnections.SimplyConnectedLocalIsomorphismLift

universe u v

/-
Nonlinear Riemann–Hilbert correspondence, proof of Lemma 3.23, around line 1455.
This is the comparison of simply connected covering groups used in the
identification of the universal cover with the product of the factor covers.
Complex analytic regularity is expressed by ContMDiff over ℂ of order ⊤.
-/

/-- The two inverse identities hold on neighborhoods of the indicated points. -/
def HasHolomorphicInverseAt (E : Type*) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (p : X → Y) (x : X) : Prop :=
  ∃ s : Y → X, ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ s (p x) ∧
    (∀ᶠ y in 𝓝 x, s (p y) = y) ∧
    (∀ᶠ z in 𝓝 (p x), p (s z) = z)

/-- A universal covering homomorphism in the complex Lie category, with
its local biholomorphic covering charts expressed by inverse germs. -/
def IsUniversalLieCover (E : Type*) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace E H]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace F G]
    (p : H →* G) : Prop :=
  SimplyConnectedSpace H ∧ Surjective p ∧ IsCoveringMap p ∧
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ p ∧
    ∀ x : H, HasHolomorphicInverseAt E F p x

/-- Apply the inverse function theorem in the actual manifold charts.
The full complex model has chart range equal to the whole model space. -/
private theorem inverseOfDifferential
    {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (f : X → Y) (x : X)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f)
    (hd : ∃ L : E ≃L[ℂ] F,
      (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x : E →L[ℂ] F) = (L : E →L[ℂ] F)) :
    HasHolomorphicInverseAt E F f x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let a := chartAt E x
  let b := chartAt F (f x)
  let g : E → F := b ∘ f ∘ a.symm
  have ax : x ∈ a.source := mem_chart_source E x
  have bx : f x ∈ b.source := mem_chart_source F (f x)
  have gx : g (a x) = b (f x) := by
    change b (f (a.symm (a x))) = b (f x)
    rw [a.left_inv ax]
  have full : Set.range (𝓘(ℂ,E) : E → E) ∈ 𝓝 (a x) :=
    Filter.mem_of_superset Filter.univ_mem (fun z _ => ⟨z, rfl⟩)
  have cg : ContDiffAt ℂ ⊤ g (a x) :=
    (contMDiffAt_iff.mp (hf x)).2.contDiffAt full
  obtain ⟨L, hL⟩ := hd
  have d : HasFDerivWithinAt g (L : E →L[ℂ] F)
      (Set.range (𝓘(ℂ,E) : E → E)) (a x) := by
    rw [← hL]
    exact ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have dg : HasFDerivAt g (L : E →L[ℂ] F) (a x) :=
    d.hasFDerivAt full
  let c := cg.toOpenPartialHomeomorph g dg (by simp)
  have hcx : a x ∈ c.source :=
    cg.mem_toOpenPartialHomeomorph_source dg (by simp)
  have hcy : b (f x) ∈ c.target := by
    rw [← gx]
    exact c.map_source hcx
  have hc : ContDiffAt ℂ ⊤ c.symm (b (f x)) := by
    rw [← gx]
    exact cg.to_localInverse dg (by simp)
  have ce : c.symm (b (f x)) = a x := by
    rw [← gx]
    exact c.left_inv hcx
  let s : Y → X := a.symm ∘ c.symm ∘ b
  have sx : s (f x) = x := by
    change a.symm (c.symm (b (f x))) = x
    rw [ce, a.left_inv ax]
  have hca : c.symm (b (f x)) ∈ a.target := by
    rw [ce]
    exact a.map_source ax
  have cb : ContinuousAt b (f x) := b.continuousAt bx
  have cs : ContinuousAt s (f x) :=
    Tendsto.comp (a.symm.continuousAt hca) (Tendsto.comp hc.continuousAt cb)
  refine ⟨s, ?_, ?_, ?_⟩
  · refine contMDiffAt_iff.mpr ⟨cs, ?_⟩
    change ContDiffWithinAt ℂ ⊤ (chartAt E (s (f x)) ∘ s ∘ b.symm)
      (Set.range (𝓘(ℂ,F) : F → F)) (b (f x))
    rw [sx]
    apply ContDiffAt.contDiffWithinAt
    apply hc.congr_of_eventuallyEq
    have h : ∀ᶠ z in 𝓝 (b (f x)), c.symm z ∈ a.target :=
      hc.continuousAt (a.open_target.mem_nhds hca)
    filter_upwards [b.open_target.mem_nhds (b.map_source bx), h] with z hz hza
    change a (a.symm (c.symm (b (b.symm z)))) = c.symm z
    rw [b.right_inv hz, a.right_inv hza]
  · have h : ∀ᶠ y in 𝓝 x, a y ∈ c.source :=
      (a.continuousAt ax) (c.open_source.mem_nhds hcx)
    filter_upwards [a.open_source.mem_nhds ax, h] with y hy hyc
    have cy : c (a y) = b (f y) := by
      change b (f (a.symm (a y))) = b (f y)
      rw [a.left_inv hy]
    change a.symm (c.symm (b (f y))) = y
    rw [← cy, c.left_inv hyc, a.left_inv hy]
  · have h : ∀ᶠ z in 𝓝 (f x), b z ∈ c.target :=
      cb (c.open_target.mem_nhds hcy)
    have h' : ∀ᶠ z in 𝓝 (f x), f (s z) ∈ b.source := by
      have t : ∀ᶠ y in 𝓝 (s (f x)), f y ∈ b.source := by
        rw [sx]
        exact (hf x).continuousAt (b.open_source.mem_nhds bx)
      exact cs t
    filter_upwards [b.open_source.mem_nhds bx, h, h'] with z hz hzc hz'
    have he : b (f (s z)) = b z := c.right_inv hzc
    exact (b.left_inv hz').symm.trans
      ((congrArg (fun w => b.symm w) he).trans (b.left_inv hz))

private theorem holomorphicLeft (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [Group X] [TopologicalSpace X] [ChartedSpace E X]
    [LieGroup 𝓘(ℂ,E) ⊤ X] (x : X) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun y : X => x * y) := by
  have hc : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun _ : X => x) := contMDiff_const
  have hi : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (id : X → X) := contMDiff_id
  exact hc.mul hi

section Groups

variable {E : Type*} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace E H]
  [LieGroup 𝓘(ℂ,E) ⊤ H]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace F G]
  [LieGroup 𝓘(ℂ,F) ⊤ G]

/-- Left translation transports the inverse at the identity to every point. -/
private theorem translatedInverse (f : H →* G)
    (h : HasHolomorphicInverseAt E F f 1) (x : H) :
    HasHolomorphicInverseAt E F f x := by
  obtain ⟨s, hs, hl, hr⟩ := h
  let v : G → G := fun z => (f x)⁻¹ * z
  have hv : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ⊤ v := holomorphicLeft F (f x)⁻¹
  have vx : v (f x) = f 1 := by simp [v]
  have hs' : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ s (v (f x)) := by
    rw [vx]
    exact hs
  have hs'' : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ (s ∘ v) (f x) :=
    hs'.comp (f x) (hv (f x))
  refine ⟨fun z => x * s (v z), ?_, ?_, ?_⟩
  · exact (holomorphicLeft E x (s (v (f x)))).comp (f x) hs''
  · have t : Tendsto (fun y : H => x⁻¹ * y) (𝓝 x) (𝓝 (x⁻¹ * x)) :=
      (holomorphicLeft E x⁻¹).continuous.continuousAt (x := x)
    rw [inv_mul_cancel] at t
    filter_upwards [t.eventually hl] with y hy
    change s (f (x⁻¹ * y)) = x⁻¹ * y at hy
    rw [map_mul, map_inv] at hy
    change x * s ((f x)⁻¹ * f y) = y
    rw [hy, ← mul_assoc, mul_inv_cancel, one_mul]
  · have t : Tendsto v (𝓝 (f x)) (𝓝 (v (f x))) :=
      hv.continuous.continuousAt (x := f x)
    rw [vx] at t
    filter_upwards [t.eventually hr] with z hz
    change f (s (v z)) = v z at hz
    rw [map_mul, hz]
    change f x * ((f x)⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- The image is an open subgroup. The kernel acts transitively on each
fiber and its nonidentity translates of an injectivity neighborhood are
disjoint from that neighborhood. The quotient covering theorem supplies
the evenly covered neighborhoods. -/
private theorem coveringFromGerms [ConnectedSpace G] (f : H →* G)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f)
    (hi : ∀ x : H, HasHolomorphicInverseAt E F f x) :
    Surjective f ∧ IsCoveringMap f := by
  have hop : IsOpenMap (f : H → G) := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hl, hr⟩ := hi x
    have hmem : s (f x) ∈ U := by
      rw [hl.self_of_nhds]
      exact hx
    have h : ∀ᶠ y in 𝓝 (f x), s y ∈ U :=
      hs.continuousAt (hU.mem_nhds hmem)
    filter_upwards [h, hr] with y hy he
    exact ⟨s y, hy, he⟩
  have ho : IsOpen (Set.range f) := by
    simpa only [Set.image_univ] using hop Set.univ isOpen_univ
  have hc : IsClosed (Set.range f) := by
    refine ⟨?_⟩
    rw [isOpen_iff_mem_nhds]
    intro z hz
    change z ∉ Set.range f at hz
    have hz1 : z⁻¹ * z ∈ Set.range f := ⟨1, by simp⟩
    have h : ∀ᶠ y in 𝓝 z, z⁻¹ * y ∈ Set.range f :=
      (holomorphicLeft F z⁻¹).continuous.continuousAt (x := z)
        (ho.mem_nhds hz1)
    filter_upwards [h] with y hy
    change y ∉ Set.range f
    obtain ⟨a, ha⟩ := hy
    rintro ⟨b, hb⟩
    apply hz
    refine ⟨b * a⁻¹, ?_⟩
    have he : f (b * a⁻¹) * f a = z * f a := by
      rw [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one, hb, ha,
        ← mul_assoc, mul_inv_cancel, one_mul]
    exact mul_right_cancel he
  have hcl : IsClopen (Set.range f) := by constructor <;> assumption
  have hs : Surjective f :=
    Set.range_eq_univ.mp (hcl.eq_univ ⟨f 1, 1, rfl⟩)
  have hq : Topology.IsQuotientMap (f : H → G) := by
    have hcont : Continuous (f : H → G) := hf.continuous
    apply hop.isQuotientMap <;> assumption
  have hcov : IsQuotientCoveringMap (f : H → G) f.ker := by
    refine {
      toIsQuotientMap := hq
      continuous_const_smul := fun k => (holomorphicLeft E (k : H)).continuous
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
    · intro x y
      constructor
      · intro h
        have hk : x * y⁻¹ ∈ f.ker := by
          change f (x * y⁻¹) = 1
          rw [map_mul, map_inv, h, mul_inv_cancel]
        refine ⟨(⟨x * y⁻¹, hk⟩ : f.ker), ?_⟩
        change x * y⁻¹ * y = x
        rw [mul_assoc, inv_mul_cancel, mul_one]
      · rintro ⟨k, hk⟩
        change (k : H) * y = x at hk
        have hker : f (k : H) = 1 := k.property
        rw [← hk, map_mul, hker, one_mul]
    · intro x
      obtain ⟨s, _, hl, _⟩ := hi x
      refine ⟨{y | s (f y) = y}, hl, ?_⟩
      rintro k ⟨w, ⟨z, hz, hzw⟩, hw⟩
      change (k : H) * z = w at hzw
      change s (f z) = z at hz
      change s (f w) = w at hw
      have hker : f (k : H) = 1 := k.property
      rw [← hzw, map_mul, hker, one_mul, hz] at hw
      apply Subtype.ext
      change (k : H) = 1
      exact mul_right_cancel (hw.symm.trans (one_mul z).symm)
  exact ⟨hs, hcov.isCoveringMap⟩

end Groups

/-- Two pointed continuous lifts of the same map agree everywhere. -/
private theorem liftsAgree
    {A : Type*} {Y : Type*} {B : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace B]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : Y → B} (hp : IsCoveringMap p) (a : A)
    (u v : A → Y) (hu : Continuous u) (hv : Continuous v)
    (ha : u a = v a) (he : ∀ x, p (u x) = p (v x)) :
    ∀ x, u x = v x := by
  let b : ContinuousMap A B := ⟨p ∘ v, hp.continuous.comp hv⟩
  obtain ⟨w, _, hw⟩ := hp.existsUnique_continuousMap_lifts b a (v a) rfl
  have eu : (⟨u, hu⟩ : ContinuousMap A Y) = w :=
    hw ⟨u, hu⟩ ⟨ha, funext he⟩
  have ev : (⟨v, hv⟩ : ContinuousMap A Y) = w :=
    hw ⟨v, hv⟩ ⟨rfl, rfl⟩
  intro x
  exact congrArg (fun t : ContinuousMap A Y => t x) (eu.trans ev.symm)

/-- Pointed lifts in the two directions are inverse. For multiplicativity
we apply uniqueness to each slice of the two lifts on the product. -/
private theorem continuousComparison
    {H : Type*} {K : Type*} {G : Type*}
    [Group H] [TopologicalSpace H] [SimplyConnectedSpace H]
    [LocallyPathConnectedSpace H]
    [Group K] [TopologicalSpace K] [SimplyConnectedSpace K]
    [LocallyPathConnectedSpace K]
    [Group G] [TopologicalSpace G]
    (f : H →* G) (q : K →* G)
    (hf : IsCoveringMap f) (hq : IsCoveringMap q)
    (lh : ∀ x : H, Continuous (fun y : H => x * y))
    (lk : ∀ x : K, Continuous (fun y : K => x * y)) :
    ∃! J : H ≃* K, Continuous J ∧ Continuous J.symm ∧
      ∀ x : H, q (J x) = f x := by
  let p : ContinuousMap H G := ⟨f, hf.continuous⟩
  let r : ContinuousMap K G := ⟨q, hq.continuous⟩
  have h1 : q 1 = f 1 := by rw [map_one, map_one]
  obtain ⟨j, ⟨j1, hj⟩, uj⟩ :=
    hq.existsUnique_continuousMap_lifts p (1 : H) (1 : K) h1
  obtain ⟨k, ⟨k1, hk⟩, _⟩ :=
    hf.existsUnique_continuousMap_lifts r (1 : K) (1 : H) h1.symm
  have jq (x : H) : q (j x) = f x := congrFun hj x
  have kf (y : K) : f (k y) = q y := congrFun hk y
  have kj : ∀ x : H, k (j x) = x :=
    liftsAgree hf (1 : H) (fun x => k (j x)) (fun x => x)
      (k.continuous.comp j.continuous) continuous_id
      (by simp only [j1, k1]) (fun x => (kf (j x)).trans (jq x))
  have jk : ∀ y : K, j (k y) = y :=
    liftsAgree hq (1 : K) (fun y => j (k y)) (fun y => y)
      (j.continuous.comp k.continuous) continuous_id
      (by simp only [k1, j1]) (fun y => (jq (k y)).trans (kf y))
  have jmul (x : H) : ∀ y : H, j (x * y) = j x * j y := by
    refine liftsAgree hq (1 : H) (fun y => j (x * y)) (fun y => j x * j y)
      (j.continuous.comp (lh x)) ((lk (j x)).comp j.continuous)
      (by simp only [mul_one, j1]) ?_
    intro y
    simp only [jq, map_mul]
  let J : H ≃* K := {
    toFun := j
    invFun := k
    left_inv := kj
    right_inv := jk
    map_mul' := jmul }
  refine ⟨J, ⟨j.continuous, k.continuous, jq⟩, ?_⟩
  rintro L ⟨hL, _, hLq⟩
  have he : (⟨L, hL⟩ : ContinuousMap H K) = j :=
    uj ⟨L, hL⟩ ⟨map_one L, funext hLq⟩
  apply MulEquiv.ext
  intro x
  exact congrArg (fun t : ContinuousMap H K => t x) he

/-- A continuous lift is holomorphic by composition with the inverse
germ of the covering projection at its value. -/
private theorem holomorphicLift
    {A : Type*} {B : Type*} {C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    {X : Type*} [TopologicalSpace X] [ChartedSpace A X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace B Y]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace C Z]
    {p : Y → Z} {u : X → Y}
    (hp : ∀ y : Y, HasHolomorphicInverseAt B C p y)
    (hu : Continuous u)
    (hpu : ContMDiff 𝓘(ℂ,A) 𝓘(ℂ,C) ⊤ (p ∘ u)) :
    ContMDiff 𝓘(ℂ,A) 𝓘(ℂ,B) ⊤ u := by
  intro x
  obtain ⟨s, hs, hl, _⟩ := hp (u x)
  apply (hs.comp x (hpu x)).congr_of_eventuallyEq
  have h : ∀ᶠ y in 𝓝 x, s (p (u y)) = u y :=
    (hu.continuousAt (x := x)) hl
  exact h.mono fun _ hy => hy.symm

private theorem locallyPathConnectedCharts (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type*) [TopologicalSpace X] [ChartedSpace E X] :
    LocallyPathConnectedSpace X := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  apply ChartedSpace.locallyPathConnectedSpace (H := E)

/-- The identity differential is the actual manifold derivative, identified
with a continuous complex-linear equivalence of the tangent models.
The conclusion gives the universal covering and the unique compatible
complex Lie group isomorphism for every other universal covering group. -/
theorem compatibleUniversalCover
    {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace E H]
    [LieGroup 𝓘(ℂ,E) ⊤ H] [SimplyConnectedSpace H]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace F G]
    [LieGroup 𝓘(ℂ,F) ⊤ G] [ConnectedSpace G]
    (f : H →* G)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f)
    (hd : ∃ L : E ≃L[ℂ] F,
      (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f (1 : H) : E →L[ℂ] F) = (L : E →L[ℂ] F)) :
    IsUniversalLieCover E F f ∧
      ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℂ D]
        [FiniteDimensional ℂ D] (K : Type v) [Group K] [TopologicalSpace K]
        [ChartedSpace D K] [LieGroup 𝓘(ℂ,D) ⊤ K]
        (q : K →* G), IsUniversalLieCover D F q →
        ∃! J : H ≃* K, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ⊤ J ∧
          ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ J.symm ∧
          ∀ x : H, q (J x) = f x := by
  have hi : ∀ x : H, HasHolomorphicInverseAt E F f x :=
    translatedInverse f (inverseOfDifferential (f : H → G) 1 hf hd)
  obtain ⟨onto, cov⟩ := coveringFromGerms f hf hi
  refine ⟨⟨inferInstance, onto, cov, hf, hi⟩, ?_⟩
  intro D _ _ _ K _ _ _ _ q hq
  obtain ⟨sk, _, cq, holoq, iq⟩ := hq
  let : SimplyConnectedSpace K := sk
  let : LocallyPathConnectedSpace H := locallyPathConnectedCharts E H
  let : LocallyPathConnectedSpace K := locallyPathConnectedCharts D K
  obtain ⟨J, ⟨cJ, cJi, over⟩, unique⟩ :=
    continuousComparison f q cov cq
      (fun x => (holomorphicLeft E x).continuous)
      (fun y => (holomorphicLeft D y).continuous)
  refine ⟨J, ⟨?_, ?_, over⟩, ?_⟩
  · refine holomorphicLift iq cJ ?_
    have h : (q : K → G) ∘ (J : H → K) = (f : H → G) := funext over
    rw [h]
    exact hf
  · refine holomorphicLift hi cJi ?_
    have h : (f : H → G) ∘ (J.symm : K → H) = (q : K → G) := by
      funext y
      change f (J.symm y) = q y
      rw [← over (J.symm y), J.apply_symm_apply]
    rw [h]
    exact holoq
  · rintro L ⟨hL, hLi, hLq⟩
    exact unique L ⟨hL.continuous, hLi.continuous, hLq⟩

end NzLean.HolomorphicConnections.SimplyConnectedLocalIsomorphismLift
