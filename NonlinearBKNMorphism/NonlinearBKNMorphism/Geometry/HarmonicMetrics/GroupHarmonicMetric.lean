import NonlinearBKNMorphism.Geometry.HarmonicMetrics.OrbitMetricEquivalence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicTargetMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical InSheets flatForm principalForm
    smoothClosed_iff_coordinates holomorphicAction_iff_coordinates)
open NzLean.NonlinearHarmonicMetrics.Corollary513
  (metricOrbit metricStabilizer MetricInFrames fiberwiseKahlerOrbitEquivalence)

namespace NzLean.NonlinearHarmonicMetrics.Definition515

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

universe u

/- Li–Sheng, arXiv:2602.13838v3, §5, Definition 5.15, line 1982.

   Lemma 5.12 takes the suspension of the universal cover by the given
   representation. Corollary 5.13 restricts its correspondence to the
   orbit of the reference Kähler form. We use that checked equivalence
   and its actual source and target subtypes throughout.

   The base is connected compact Kähler. The fiber is Kähler without a
   compactness requirement. The action is faithful and holomorphic.
   Assumption 5.14 concerns G and the stabilizer of the chosen form.
   Reductivity of the representation is a hypothesis of the subsequent
   existence theorem, independent of the definition below. -/

/-- A holomorphic linear representation, expressed in a complex basis. -/
def holomorphicRepresentation (G : ComplexManifold.{u}) [Group G.carrier]
    (n : ℕ) (A : G.carrier →* Module.End ℂ (Fin n → ℂ)) : Prop :=
  ∀ (v : Fin n → ℂ) (i : Fin n),
    ContMDiff 𝓘(ℂ, G.model) 𝓘(ℂ, ℂ) ∞
      (fun g : G.carrier => A g v i)

/-- The operator representing the inverse group element is an inverse
    linear operator. Thus the representation takes values in GL. -/
theorem representation_inverse (G : ComplexManifold.{u}) [Group G.carrier]
    (n : ℕ) (A : G.carrier →* Module.End ℂ (Fin n → ℂ))
    (g : G.carrier) (v : Fin n → ℂ) : A (g⁻¹) (A g v) = v := by
  have e : A (g⁻¹) * A g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  exact congrArg (fun L : Module.End ℂ (Fin n → ℂ) => L v) e

/-- The real Lie algebra of K in the identity chart of G, described
    by velocities of smooth curves in the subgroup. -/
def subgroupVelocity (G : ComplexManifold.{u}) [NormedSpace ℝ G.model]
    [Group G.carrier] (K : Subgroup G.carrier) (v : G.model) : Prop :=
  ∃ c : ℝ → G.carrier, c 0 = 1 ∧ (∀ t : ℝ, c t ∈ K) ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, G.model) ∞ c ∧
    HasDerivAt (fun t : ℝ => chartAt G.model (1 : G.carrier) (c t)) v 0

/-- Assumption 5.14 in the compact-real-form characterization of
    connected complex linear reductive Lie groups. The linearity
    convention is also used explicitly in the proof of Proposition
    5.19 when choosing a faithful representation to compare reductions.
    The specified subgroup is compact and the complexification map
    from its real Lie algebra is bijective. The unique pair expresses
    precisely the real direct sum 𝔤 = 𝔨 ⊕ i𝔨. No further maximality or
    invariant-complement hypothesis is imposed on the pair. -/
def reductiveWithCompactRealForm (G : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [Group G.carrier] (K : Subgroup G.carrier) : Prop :=
  (∃ (n : ℕ) (A : G.carrier →* Module.End ℂ (Fin n → ℂ)),
    holomorphicRepresentation G n A ∧ Function.Injective A) ∧
  IsCompact (K : Set G.carrier) ∧
  ∀ v : G.model, ∃! xy : G.model × G.model,
    subgroupVelocity G K xy.1 ∧ subgroupVelocity G K xy.2 ∧
    v = xy.1 + Complex.I • xy.2

section LoopConvention

variable {X : Type u} [TopologicalSpace X] {x : X}

/-- This checks the multiplication convention against Mathlib's
    actual fundamental group and path concatenation. Traversing c
    and then c' gives the product with c' on the left. -/
theorem loopProduct (c c' : Path x x) :
    FundamentalGroup.fromPath (X := X) (x := x) ⟦c.trans c'⟧ =
      FundamentalGroup.fromPath (X := X) (x := x) ⟦c'⟧ *
      FundamentalGroup.fromPath (X := X) (x := x) ⟦c⟧ := by
  first
  | rfl
  | apply CategoryTheory.Iso.ext
    rfl

/-- The inverse convention for left deck transformations follows from
    the multiplication calculation, independently of any covering or
    endpoint hypothesis. The second lift is transported by the deck
    transformation determined by the first lift. -/
theorem inverseLoopAction {D : Type u} [MulAction (FundamentalGroup X x) D]
    (c c' : Path x x) (d : D) :
    (FundamentalGroup.fromPath (X := X) (x := x) ⟦c.trans c'⟧)⁻¹ • d =
      (FundamentalGroup.fromPath (X := X) (x := x) ⟦c⟧)⁻¹ •
        ((FundamentalGroup.fromPath (X := X) (x := x) ⟦c'⟧)⁻¹ • d) := by
  rw [loopProduct, mul_inv_rev, mul_smul]

end LoopConvention

section Coordinates

variable {B : Type*} {V : Type*} {P : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace P] [ChartedSpace V P]

/-- A pairing in the chart centered at p. Its two arguments are
    transported to the preferred tangent coordinates at the point
    of evaluation by the derivative of the coordinate transition. -/
def chartPairing (m : P → V → V → ℝ) (p : P) (z u v : V) : ℝ :=
  let χ := chartAt V p
  let x := χ.symm z
  let L := fderiv ℝ (fun w : V => chartAt V x (χ.symm w)) z
  m x (L u) (L v)

/-- The real derivative of a self-map in the preferred charts. -/
def mappedVector (F : P → P) (x : P) (v : V) : V :=
  fderiv ℝ (fun z : V => chartAt V (F x) (F ((chartAt V x).symm z)))
    (chartAt V x x) v

/-- Both arguments of the imported bilinear reparametrization are
    acted on by the same linear map. -/
theorem reparam_eval (w : V →L[ℝ] V →L[ℝ] ℝ) (L : V →L[ℝ] V)
    (u v : V) : reparam w L u v = w (L u) (L v) := rfl

/-- The pullback used by Corollary 5.13 is the differential pullback
    of the actual two-form. -/
theorem pullTwo_eval (w : P → V →L[ℝ] V →L[ℝ] ℝ) (F : P → P)
    (x : P) (u v : V) :
    pullTwo w F x u v = w (F x) (mappedVector F x u) (mappedVector F x v) :=
  rfl

/-- The tensor chart used by the flat-frame smoothness criterion
    agrees definitionally with the coordinate transport used here. -/
theorem twoChart_eval (w : P → V →L[ℝ] V →L[ℝ] ℝ)
    (p : P) (z u v : V) :
    twoChart w p z u v =
      chartPairing (fun x a b => w x a b) p z u v := rfl

/-- At the center of the chart the transition derivative is the
    identity. This also checks the tangent-coordinate convention. -/
theorem chartPairing_center (m : P → V → V → ℝ) (x : P) (u v : V) :
    chartPairing m x (chartAt V x x) u v = m x u v := by
  have hx := mem_chart_source V x
  have hd :
      fderiv ℝ (fun z : V => chartAt V x ((chartAt V x).symm z))
        (chartAt V x x) = ContinuousLinearMap.id ℝ V := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) (chartAt V x x)).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [(chartAt V x).open_target.mem_nhds
      ((chartAt V x).map_source hx)] with z hz
    exact (chartAt V x).right_inv hz
  simp only [chartPairing, (chartAt V x).left_inv hx, hd,
    ContinuousLinearMap.id_apply]

theorem twoChart_center (w : P → V →L[ℝ] V →L[ℝ] ℝ) (x : P) :
    twoChart w x (chartAt V x x) = w x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact chartPairing_center (fun y a b => w y a b) x u v

private theorem skew_of_diagonal (m : V →L[ℝ] V →L[ℝ] ℝ)
    (hd : ∀ v : V, m v v = 0) (u v : V) : m u v = -m v u := by
  have h : m u v + m v u = 0 := by
    simpa only [map_add, ContinuousLinearMap.add_apply, hd u, hd v,
      zero_add, add_zero, add_comm] using hd (u + v)
  calc
    m u v = m u v + m v u - m v u := by simp
    _ = -m v u := by rw [h, zero_sub]

/-- A smooth bijection preserving the Riemannian pairing. -/
def smoothMetricIsometry (m : P → V →L[ℝ] V →L[ℝ] ℝ) (F : P → P) : Prop :=
  Function.Bijective F ∧ ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ F ∧
  ∀ (x : P) (u v : V),
    m (F x) (mappedVector F x u) (mappedVector F x v) = m x u v

/-- Smooth homogeneous Riemannian symmetric space with projection p.
    The projection is smooth with smooth local sections. The pairing
    is smooth, symmetric, positive definite and invariant under the
    left action. Each point has an involutive isometry fixing it with
    derivative minus the identity. -/
def symmetricQuotientGeometry (G : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [Group G.carrier]
    (p : G.carrier → P) (m : P → V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  let g : P → V → V → ℝ := fun x u v => m x u v
  T2Space P ∧ SecondCountableTopology P ∧ IsManifold 𝓘(ℝ, V) ∞ P ∧
  ContMDiff 𝓘(ℝ, G.model) 𝓘(ℝ, V) ∞ p ∧
  (∀ x : P, ∃ s : P → G.carrier,
    ∀ᶠ y in 𝓝 x, p (s y) = y ∧
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, G.model) ∞ s y) ∧
  (∀ (x : P) (u v : V), m x u v = m x v u) ∧
  (∀ (x : P) (u : V), u ≠ 0 → 0 < m x u u) ∧
  (∀ (x : P) (z : V), z ∈ (chartAt V x).target →
    ∀ u v : V, ContDiffAt ℝ ∞ (fun w : V => chartPairing g x w u v) z) ∧
  (∀ a : G.carrier, ∃ L : P → P,
    (∀ b : G.carrier, L (p b) = p (a * b)) ∧ smoothMetricIsometry m L) ∧
  ∀ x : P, ∃ r : P → P, Function.Involutive r ∧ r x = x ∧
    smoothMetricIsometry m r ∧ ∀ v : V, mappedVector r x v = -v

/-- The coordinate Koszul equation for constant coordinate fields.
    This determines the Levi-Civita Christoffel map at b. -/
def koszulAt (g : B → B → B → ℝ) (b : B) (Γ : B → B → B) : Prop :=
  ∀ u v w : B,
    2 * g b (Γ u v) w =
      fderiv ℝ (fun x => g x v w) b u +
      fderiv ℝ (fun x => g x u w) b v -
      fderiv ℝ (fun x => g x u v) b w

/-- Vanishing of the trace of the covariant Hessian. The matrix a is
    the inverse metric in the real basis e. Both connection terms are
    constrained by the Koszul equations of their respective metrics.
    The contraction is the existing PaperGeometry tension field. -/
def zeroTensionInCharts (g : B → B → B → ℝ) (m : V → V → V → ℝ)
    (h : B → V) (b : B) : Prop :=
  ContDiffAt ℝ ∞ h b ∧
  ∃ (n : ℕ) (e : Module.Basis (Fin n) ℝ B) (a : Fin n → Fin n → ℝ)
    (ΓB : B → B → B) (ΓT : V → V → V),
    (∀ i j : Fin n,
      (∑ k : Fin n, a i k * g b (e k) (e j)) =
        if i = j then (1 : ℝ) else 0) ∧
    koszulAt g b ΓB ∧ koszulAt m (h b) ΓT ∧
    HarmonicReduction.tension (fun i : Fin n => e i) a ΓB ΓT h b = 0

/-- The source metric on the universal cover is the pullback of
    ωS(u,Jv). A continuous local inverse of the covering through each
    lift provides source coordinates for the tension equation. -/
def harmonicInSheets (S : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    {D : Type u} [TopologicalSpace D] (π : D → S.carrier)
    (ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (m : P → V →L[ℝ] V →L[ℝ] ℝ) (h : D → P) : Prop :=
  Continuous h ∧
  ∀ d : D,
    let x := π d
    let χ := chartAt S.model x
    let b := χ x
    let φ := chartAt V (h d)
    let g : S.carrier → S.model → S.model → ℝ :=
      fun s u v => ωS s u (Complex.I • v)
    let r : P → V → V → ℝ := fun y u v => m y u v
    ∃ σ : S.model → D, σ b = d ∧
      (∀ᶠ z in 𝓝 b, ContinuousAt σ z ∧ π (σ z) = χ.symm z) ∧
      zeroTensionInCharts (chartPairing g x) (chartPairing r (h d))
        (fun z => φ (h (σ z))) b

end Coordinates

/-- The Kähler predicate of ConnectedActionPreservesKahlerClass uses
    the imported SmoothClosed condition, simultaneous J-invariance and
    positivity on complex lines. Its coordinate characterization gives
    smoothness and alternation. In particular the sign convention in
    harmonicInSheets gives a symmetric positive definite pairing.
    The converse retains the full original closedness condition. -/
theorem kahler_metric_coordinates (M : ComplexManifold.{u})
    [NormedSpace ℝ M.model] [IsScalarTower ℝ ℂ M.model]
    [FiniteDimensional ℂ M.model]
    (w : M.carrier → M.model →L[ℝ] M.model →L[ℝ] ℝ) :
    IsKahler w ↔
      SmoothClosed w ∧
      (∀ (a : M.carrier) (z : M.model), z ∈ (chartAt M.model a).target →
        ContDiffAt ℝ ∞ (twoChart w a) z) ∧
      (∀ (x : M.carrier) (u v : M.model), w x u v = -w x v u) ∧
      (∀ (x : M.carrier) (u v : M.model),
        w x (Complex.I • u) (Complex.I • v) = w x u v) ∧
      (∀ (x : M.carrier) (u v : M.model),
        w x u (Complex.I • v) = w x v (Complex.I • u)) ∧
      ∀ (x : M.carrier) (v : M.model), v ≠ 0 → 0 < w x v (Complex.I • v) := by
  constructor
  · intro hw
    have hc := hw.1
    rw [smoothClosed_iff_coordinates] at hc
    have ha (x : M.carrier) (u v : M.model) : w x u v = -w x v u := by
      have hz := (chartAt M.model x).map_source (mem_chart_source M.model x)
      first
      | exact hc.1 x u v
      | exact hc.2.1 x u v
      | grind
      | rw [← twoChart_center w x]
        grind
      | refine skew_of_diagonal (w x) ?_ u v
        intro t
        first
        | grind
        | rw [← twoChart_center w x]
          grind
    refine ⟨hw.1, ?_, ha, hw.2.1, ?_, hw.2.2⟩
    · intro a z hz
      first
      | exact hc.1 a z hz
      | exact hc.2.1 a z hz
      | exact (hc.2 a z hz).1
      | exact (hc a z hz).1
      | grind
    · intro x u v
      have e := hw.2.1 x v (Complex.I • u)
      rw [← mul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at e
      exact (ha x u (Complex.I • v)).trans e
  · rintro ⟨hc, _, _, hJ, _, hp⟩
    exact ⟨hc, hJ, hp⟩

/-- The actual coset space carries the quotient topology. A finite
    dimensional real atlas and invariant pairing realize its symmetric
    space geometry and the map must satisfy the tension equation in
    that geometry. -/
def harmonicOnQuotient (S G : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [NormedSpace ℝ G.model] [Group G.carrier]
    {D : Type u} [TopologicalSpace D] (π : D → S.carrier)
    (ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (K : Subgroup G.carrier) (h : D → G.carrier ⧸ K) : Prop :=
  let Q := G.carrier ⧸ K
  let p : G.carrier → Q := fun g => QuotientGroup.mk g
  letI : TopologicalSpace Q :=
    TopologicalSpace.coinduced p (inferInstance : TopologicalSpace G.carrier)
  ∃ n : ℕ,
    let V := Fin n → ℝ
    ∃ A : ChartedSpace V Q,
      letI : ChartedSpace V Q := A
      ∃ m : Q → (V →L[ℝ] V →L[ℝ] ℝ),
        symmetricQuotientGeometry G p m ∧ harmonicInSheets S π ωS m h

section Suspension

/- The first component of deck supplies exactly the deck data of the
   imported Corollary 5.13. The second identifies that action with
   the fundamental group of the given base through actual path lifts.
   The checked loopProduct and inverseLoopAction lemmas explain the
   inverse in the endpoint formula. -/

variable (S G Y : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      ((∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
       (∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)) ∧
      (∃ d₀ : D, π d₀ = s₀ ∧
        ∀ (c : Path s₀ s₀) (d : D),
          (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
            d = (FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧)⁻¹ • d₀))

/-- Expand the imported smooth-family test in both directions. It is
    joint smoothness in the base and fiber coordinates on each sheet. -/
theorem inSheets_iff_coordinates
    (h : D → Y.carrier → Y.model →L[ℝ] Y.model →L[ℝ] ℝ) :
    InSheets S.model π h ↔
      ∀ (U : Set S.carrier) (σ : S.carrier → D), IsOpen U →
        (∀ s ∈ U, ContinuousAt σ s ∧ π (σ s) = s) →
        ∀ s ∈ U, ∀ (b : Y.carrier) (z : Y.model),
          z ∈ (chartAt Y.model b).target →
          ContDiffAt ℝ ∞ (fun t : S.model × Y.model =>
            twoChart (h (σ ((chartAt S.model s).symm t.1))) b t.2)
            (chartAt S.model s s,z) := by
  constructor
  · intro H U σ hU hσ
    exact H U σ ⟨hU,hσ⟩
  · rintro H U σ ⟨hU,hσ⟩
    exact H U σ hU hσ

/-- Expand SmoothVertical using the vertical derivative of the inverse
    suspension chart. The derivative is taken with the lift fixed.
    The coefficient is evaluated at the actual flat-bundle point and
    reparam_eval specifies its two tangent arguments. -/
theorem smoothVertical_iff_coordinates
    (C : FlatTotal D ρ Y.carrier ≃ S.carrier × Y.carrier)
    (η : FlatTotal D ρ Y.carrier → Y.model →L[ℝ] Y.model →L[ℝ] ℝ) :
    SmoothVertical S.model ρ π C η ↔
      ∀ (U : Set S.carrier) (σ : S.carrier → D), IsOpen U →
        (∀ s ∈ U, ContinuousAt σ s ∧ π (σ s) = s) →
        ∀ s ∈ U, ∀ (b : Y.carrier) (z : Y.model),
          z ∈ (chartAt Y.model b).target →
          ContDiffAt ℝ ∞ (fun t : S.model × Y.model =>
            let d := σ ((chartAt S.model s).symm t.1)
            let y := (chartAt Y.model b).symm t.2
            let f : Y.carrier → Y.carrier := fun a => (C (xRep ρ d a)).2
            let L := fderiv ℝ (fun r : Y.model =>
              chartAt Y.model (f y) (f ((chartAt Y.model b).symm r))) t.2
            reparam (η (xRep ρ d y)) L) (chartAt S.model s s,z) := by
  constructor
  · intro H U σ hU hσ
    exact H U σ ⟨hU,hσ⟩
  · rintro H U σ ⟨hU,hσ⟩
    exact H U σ hU hσ

/-- Li–Sheng, Definition 5.15. The input is a smooth fiberwise Kähler
    metric on the suspension. Its G-model condition is enforced by
    equality with the underlying metric of the inverse image of an
    orbit-valued map under Corollary 5.13.

    The target subtype of e consists of smooth ρ-equivariant maps.
    The equivalence q identifies the coset gK with the inverse pullback
    of the reference form by g. The composite q.symm ∘ h is required
    to have zero Riemannian tension on the universal cover.

    This is the metric predicate used by Proposition 5.19. The
    Donaldson–Corlette existence result of Theorem 5.16 and the Higgs
    comparison of Proposition 5.19 remain separate mathematical steps.
    The parent Theorem 1.16 (= 6.32) still requires the geometry of
    arbitrary curve families, the moduli spaces and the nonabelian
    Hodge comparison. -/
def IsGHarmonic
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
    (_h514 : reductiveWithCompactRealForm G (metricStabilizer hol ωY.val))
    (ωXS :
      let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
      {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η}) : Prop :=
  let correspondence := fiberwiseKahlerOrbitEquivalence S G Y hol s₀ ρ π cover deck.1 ωY
  let q := Classical.choose correspondence.1
  let e := Classical.choose (ExistsUnique.exists correspondence.2.2.2.2)
  ∃ h, (e.symm h).val = ωXS.val ∧
    harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val)
      (fun d : D => q.symm (h.val d))

variable
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
    (h514 : reductiveWithCompactRealForm G (metricStabilizer hol ωY.val))
    (ωXS :
      let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
      {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η})

/-- Equivalently, the given metric admits a modeled-metric subtype
    witness whose forward image under Corollary 5.13 is harmonic.
    Both directions are proved using the inverse laws of the checked
    equivalence. -/
theorem isGHarmonic_iff_forward :
    let corr := fiberwiseKahlerOrbitEquivalence S G Y hol s₀ ρ π cover deck.1 ωY
    let q := Classical.choose corr.1
    let e := Classical.choose (ExistsUnique.exists corr.2.2.2.2)
    IsGHarmonic S G Y hol s₀ ρ π cover deck ωS ωY h514 ωXS ↔
      ∃ η, harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val)
        (fun d : D => q.symm ((e η).val d)) ∧ η.val = ωXS.val := by
  intro corr q e
  change (∃ h, (e.symm h).val = ωXS.val ∧
    harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val)
      (fun d : D => q.symm (h.val d))) ↔ _
  constructor
  · rintro ⟨h, hm, ht⟩
    refine ⟨e.symm h, ?_, hm⟩
    rw [e.apply_symm_apply]
    exact ht
  · rintro ⟨η, ht, hm⟩
    refine ⟨e η, ?_, ht⟩
    rw [e.symm_apply_apply]
    exact hm

/-- Coordinate consequences of the definition. These expose joint
    holomorphicity, smooth coefficients in sheets, inverse-pullback
    equivariance, the principal-frame formula and the actual vertical
    differential. The lifted-loop assertion links the transformation
    of the orbit map to the given fundamental group representation. -/
theorem IsGHarmonic.readout
    (hω : IsGHarmonic S G Y hol s₀ ρ π cover deck ωS ωY h514 ωXS) :
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    let O := metricOrbit hol ωY.val
    let K := metricStabilizer hol ωY.val
    (Continuous (fun q : G.carrier × Y.carrier => q.1 • q.2) ∧
      ∀ (a : G.carrier) (b c : Y.carrier) (u : G.model) (z : Y.model),
        u ∈ (chartAt G.model a).target → z ∈ (chartAt Y.model b).target →
        (chartAt G.model a).symm u • (chartAt Y.model b).symm z ∈
          (chartAt Y.model c).source →
        let R : G.model × Y.model → Y.model := fun q =>
          chartAt Y.model c ((chartAt G.model a).symm q.1 •
            (chartAt Y.model b).symm q.2)
        ContDiffAt ℝ ∞ R (u,z) ∧
        (∀ v : G.model, fderiv ℝ (fun t : G.model => R (t,z)) u (Complex.I • v) =
          Complex.I • fderiv ℝ (fun t : G.model => R (t,z)) u v) ∧
        ∀ w : Y.model, fderiv ℝ (fun t : Y.model => R (u,t)) z (Complex.I • w) =
          Complex.I • fderiv ℝ (fun t : Y.model => R (u,t)) z w) ∧
    (MetricInFrames ρ C ωY.val ωXS.val ∧
      InSheets S.model π (flatForm ρ C ωXS.val) ∧
      ∀ p, IsKahler (principalForm ρ C ωXS.val p)) ∧
    ∃ q : (G.carrier ⧸ K) ≃ ↥O,
      (∀ g : G.carrier, (q (QuotientGroup.mk g)).val =
        pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      ∃ h : D → ↥O,
        (∀ (U : Set S.carrier) (σ : S.carrier → D), IsOpen U →
          (∀ s ∈ U, ContinuousAt σ s ∧ π (σ s) = s) →
          ∀ s ∈ U, ∀ (b : Y.carrier) (z : Y.model),
            z ∈ (chartAt Y.model b).target →
            ContDiffAt ℝ ∞ (fun t : S.model × Y.model =>
              twoChart (h (σ ((chartAt S.model s).symm t.1))).val b t.2)
              (chartAt S.model s s,z) ∧
            ContDiffAt ℝ ∞ (fun t : S.model × Y.model =>
              twoChart (flatForm ρ C ωXS.val
                (σ ((chartAt S.model s).symm t.1))) b t.2)
              (chartAt S.model s s,z)) ∧
        (∀ (γ : FundamentalGroup S.carrier s₀) (d : D),
          (h (γ • d)).val = pullTwo (h d).val
            (fun y : Y.carrier => (ρ γ)⁻¹ • y)) ∧
        (∃ d₀ : D, π d₀ = s₀ ∧
          ∀ c : Path s₀ s₀,
            let γ := FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧
            (∃ l : Path d₀ (γ⁻¹ • d₀), ∀ t, π (l t) = c t) ∧
            ∀ (d : D) (l : Path d₀ d), (∀ t, π (l t) = c t) →
              d = γ⁻¹ • d₀ ∧
              (h d).val = pullTwo (h d₀).val
                (fun y : Y.carrier => ρ γ • y)) ∧
        (∀ d : D, flatForm ρ C ωXS.val d = (h d).val) ∧
        (∀ (d : D) (g : G.carrier),
          principalForm ρ C ωXS.val (pRep ρ d g) =
            pullTwo (h d).val (fun y : Y.carrier => g • y)) ∧
        (∀ (d : D) (y : Y.carrier) (u v : Y.model),
          let f : Y.carrier → Y.carrier := fun z => (C (xRep ρ d z)).2
          let L := fderiv ℝ
            (fun z : Y.model => chartAt Y.model (f y)
              (f ((chartAt Y.model y).symm z))) (chartAt Y.model y y)
          (h d).val y u v = ωXS.val (xRep ρ d y) (L u) (L v)) ∧
        harmonicOnQuotient S G π ωS.val K (fun d : D => q.symm (h d)) := by
  intro C O K
  let corr := fiberwiseKahlerOrbitEquivalence S G Y hol s₀ ρ π cover deck.1 ωY
  let q := Classical.choose corr.1
  let e := Classical.choose (ExistsUnique.exists corr.2.2.2.2)
  have he := Classical.choose_spec (ExistsUnique.exists corr.2.2.2.2)
  have ha := (holomorphicAction_iff_coordinates
    (A := G.model) (E := Y.model) (G := G.carrier) (Y := Y.carrier)).mp hol
  change (∃ h, (e.symm h).val = ωXS.val ∧
    harmonicOnQuotient S G π ωS.val K (fun d : D => q.symm (h.val d))) at hω
  obtain ⟨h, hm, ht⟩ := hω
  refine ⟨ha, ?_, q, Classical.choose_spec corr.1, h.val,
    ?_, h.property.2, ?_, ?_, ?_, ?_, ht⟩
  · rw [← hm]
    have hf := corr.2.2.2.1 (e.symm h)
    exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  · intro U σ hU hσ s hs b z hz
    constructor
    · exact h.property.1 U σ ⟨hU,hσ⟩ s hs b z hz
    · rw [← hm]
      exact (corr.2.2.2.1 (e.symm h)).2.1 U σ ⟨hU,hσ⟩ s hs b z hz
  · obtain ⟨d₀, hd₀, hEnd⟩ := deck.2
    refine ⟨d₀, hd₀, ?_⟩
    intro c γ
    constructor
    · exact (hEnd c (γ⁻¹ • d₀)).mpr rfl
    · intro d l hl
      have hd : d = γ⁻¹ • d₀ := (hEnd c d).mp ⟨l, hl⟩
      refine ⟨hd, ?_⟩
      rw [hd]
      have hγ : (h.val (γ⁻¹ • d₀)).val =
          pullTwo (h.val d₀).val (fun y : Y.carrier => (ρ (γ⁻¹))⁻¹ • y) :=
        h.property.2 (γ⁻¹) d₀
      simpa only [map_inv, inv_inv] using hγ
  · intro d
    rw [← hm]
    exact he.2.1 h d
  · intro d g
    rw [← hm]
    exact he.2.2.1 h d g
  · intro d y u v f L
    rw [← hm]
    calc
      (h.val d).val y u v = ((e (e.symm h)).val d).val y u v := by
        rw [e.apply_symm_apply]
      _ = (e.symm h).val (xRep ρ d y) (L u) (L v) :=
        he.2.2.2.1 (e.symm h) d y u v

end Suspension

end NzLean.NonlinearHarmonicMetrics.Definition515

end