import ComplexFiberBundle.Geometry.Twisting.QuotientLifting
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv 2602.13838v3, §6.1, Proposition 6.9, prop:twisted_existence.

We use the geometric objects of Lemma 6.8. In
ComplexBundles.ComplexFiberBundle, lines 105–158, ComplexFiberBundleOver
has exactly a surjective smooth projection with smooth local product
trivializations, a vertical endomorphism J, its square law, smoothness
on vertical sections and BracketClosed for the graph v−iJv. The
conjugate graph T01 consists of v+iJv.

DolbeaultGraphTranslation, lines 325 and 350–366, defines barClass in
the quotient of the complex tangent by T01. The additive maps H.op
are conjugate linear, project to (b,Ib) on every representative and
have smooth local real-linear representatives.

RelativeKoszulBrackets, lines 109–139, uses a real bilinear metric.
Its five Kähler conditions are smoothness on vertical tests, symmetry,
positive definiteness, skew adjointness of J and vertical closedness.
For ω(u,v)=g(Ju,v), dOmega is the cyclic sum of Uω(Z,W)−ω([U,Z],W).
The independence of this condition from the auxiliary projection in
br is checked in kahler_change_dolbeault.

The local coefficient hypothesis uses the real holomorphic Killing
equations with the actual tangent brackets. Their equivalence to the
symmetry equations used in the correction is established in
infinitesimal_iff_holomorphicKilling. Vertical test germs attain every
vertical antiholomorphic vector by vertical_test_through.

The parameter b in the imported graph convention represents b+iIb or
b-iIb. NormalizedCoefficients, normalized_components and
projected_lifting_iff check the passage to the conventional projections
with factor 1/2 for both operators and the twist.

VerticalBracketTests, lines 206–215 and 267–277, gives the two complex
brackets and the Dolbeault lifting assumption. Its LiftCondition tests
[R−iT,U+iJU] in T01. The zero direction of DolbeaultCondition proves
involutivity for arbitrary smooth T01 germs. Consequently the test is
independent of the representative. The local section comparison also
allows arbitrary smooth base directions in the holomorphic frame.

The base partition of unity patches both splittings simultaneously.
The final result uses exactly solutions from TwistedLiftAffineSpace,
line 102, and the preceding theorem gives the full quotient tests.

The parent Theorem 1.16 (= 6.32) still needs the geometry of arbitrary
curve families, the moduli spaces and the nonabelian Hodge comparison.
-/

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open LiftConstruction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w z

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y) (H : Dolbeault P)
  (g : VerticalMetric P)

/-- The symplectic atlas can be refined to the holomorphic coordinate
domains where smooth coefficient decompositions are given. The model
form Ω is common to every trivialization. The lifting test concerns
the translated product splitting, before the local correction. -/
def HasTwistedSymplecticAtlas (theta : Forms P) : Prop :=
  ∃ Ω : Y → ModelForm F,
    (∀ y, ContDiffAt ℝ ∞ (modelCoefficients Ω y) (center F y)) ∧
    ∀ s : S, ∃ O : Set S, s ∈ O ∧
      ∃ C : SymplecticProduct P g Ω O,
        Nonempty (NormalizedCoefficients P H g O C.horizontal) ∧
        ∀ a, P.f a ∈ O → ∀ b : B,
          LiftOnGerms P a
            (sample P.f (C.horizontal + displacement P theta) a ((2 : ℝ)⁻¹ • b))
            (sample P.f (C.horizontal + displacement P theta) a
              (Complex.I • ((2 : ℝ)⁻¹ • b)))

/-- On every product domain the normalized test in the atlas hypothesis
is equivalent to lifting every smooth local base section, with arbitrary
smooth representatives of its quotient class. -/
theorem product_lifting_iff_localSections
    (hbar : DolbeaultCondition P H)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    {Ω : Y → ModelForm F} {O : Set S} (C : SymplecticProduct P g Ω O)
    (a : X) (ha : P.f a ∈ O) :
    (∀ b : B, LiftOnGerms P a
      (sample P.f (C.horizontal + displacement P theta) a ((2 : ℝ)⁻¹ • b))
      (sample P.f (C.horizontal + displacement P theta) a
        (Complex.I • ((2 : ℝ)⁻¹ • b)))) ↔
      LiftOnLocalSections P a (C.horizontal + displacement P theta) := by
  have hs (b : B) : RegularAt a
      (sample P.f (C.horizontal + displacement P theta) a b) :=
    LiftConstruction.regular_add (product_regular P g C a ha b) (htheta a b)
  rw [projected_lifting_iff P a (C.horizontal + displacement P theta),
    localSections_iff_quotient P H hbar a (C.horizontal + displacement P theta) hs]
  exact ⟨quotient_of_germ_tests P H hbar a _ hs, tests_of_quotient P a _ hs⟩

/-- Local families are required to be regular only over their own
open sets. Subordination supplies zero germs elsewhere. Local finiteness
reduces the differential conditions to finite sums. -/
private theorem partition_gluing
    [IsManifold 𝓘(ℝ, B) ∞ S]
    (O : S → Set S) (ho : ∀ i, IsOpen (O i)) (hc : ∀ s, s ∈ O s)
    (L : S → Family B F X) (D : Family B F X)
    (hl : ∀ i a, P.f a ∈ O i → GoodAt P H g a 1 (L i) (L i + D)) :
    ∃ K : Family B F X, ∀ a, GoodAt P H g a 1 K (K + D) := by
  classical
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  letI : ProperSpace B := FiniteDimensional.proper ℝ B
  letI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace B S
  have cover : (Set.univ : Set S) ⊆ ⋃ i, O i := by
    intro s _
    exact Set.mem_iUnion.mpr ⟨s, hc s⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, B) (isClosed_univ : IsClosed (Set.univ : Set S)) O ho cover
  let w (i : S) (x : X) : ℝ := ρ i (P.f x)
  let A (i : S) : Family B F X := scaleFamily (w i) (L i)
  let T (i : S) : Family B F X := scaleFamily (w i) (L i + D)
  let K : Family B F X := fun x => ∑ᶠ i, A i x
  have lf : LocallyFinite (fun i => closure (Function.support (fun s => ρ i s))) :=
    ρ.toPartitionOfUnity.locallyFinite_tsupport
  refine ⟨K, ?_⟩
  intro a
  have hp : ContinuousAt P.f a := (P.smooth a).continuousAt
  have hw (i : S) : BasicAt P a (w i) := by
    refine basic_pullback P (a := a) (k := fun s => ρ i s) ?_
    have hs : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, ℝ) ∞ (fun s => ρ i s) (P.f a) :=
      (ρ i).contMDiff _
    have h := (contMDiffAt_iff.mp hs).2
    change ContDiffWithinAt ℝ ∞
      (fun q => ρ i (back B (P.f a) q)) (Set.range (id : B → B))
      (center B (P.f a)) at h
    rw [Set.range_id, contDiffWithinAt_univ] at h
    exact h
  have good (i : S) : GoodAt P H g a (w i a) (A i) (T i) := by
    by_cases hi : P.f a ∈ O i
    · exact good_scale P H g (hw i) (hl i a hi)
    · have hn : P.f a ∉ closure (Function.support (fun s => ρ i s)) := by
        intro h
        exact hi (hρ i h)
      have hz : ∀ᶠ x in 𝓝 a, w i x = 0 := by
        have hmem : ∀ᶠ x in 𝓝 a,
            P.f x ∈ (closure (Function.support (fun s => ρ i s)))ᶜ :=
          hp.tendsto (isClosed_closure.isOpen_compl.mem_nhds hn)
        filter_upwards [hmem] with x hx
        by_contra h
        exact hx (subset_closure h)
      rw [hz.self_of_nhds]
      refine good_congr P H g (good_zero P H g a) ?_ ?_
      · filter_upwards [hz] with x hx
        change w i x • L i x = 0
        rw [hx, zero_smul]
      · filter_upwards [hz] with x hx
        change w i x • (L i + D) x = 0
        rw [hx, zero_smul]
  obtain ⟨V, hV, hfin⟩ := lf (P.f a)
  let t := hfin.toFinset
  have active (s : S) (hs : s ∈ V) (i : S) (hi : ρ i s ≠ 0) : i ∈ t := by
    have ht : s ∈ closure (Function.support (fun z => ρ i z)) :=
      subset_closure hi
    apply hfin.mem_toFinset.mpr
    first | exact ⟨s, ht, hs⟩ | exact ⟨s, hs, ht⟩
  have near : ∀ᶠ x in 𝓝 a,
      (∑ i ∈ t, w i x) = 1 ∧ K x = (∑ i ∈ t, A i) x := by
    have hv : ∀ᶠ x in 𝓝 a, P.f x ∈ V := hp.tendsto hV
    filter_upwards [hv] with x hx
    constructor
    · have ht : ρ.finsupport (P.f x) ⊆ t := by
        intro i hi
        exact active (P.f x) hx i ((ρ.mem_finsupport (P.f x)).mp hi)
      exact ρ.sum_finsupport' (P.f x) (Set.mem_univ _) ht
    · rw [Finset.sum_apply]
      unfold K
      apply finsum_eq_sum_of_support_subset
      intro i hi
      apply active _ hx i
      intro hzero
      apply hi
      change ρ i (P.f x) • L i x = 0
      rw [hzero, zero_smul]
  have hT : K + D =ᶠ[𝓝 a] ∑ i ∈ t, T i := by
    filter_upwards [near] with x hx
    rw [Pi.add_apply, hx.2, Finset.sum_apply, Finset.sum_apply]
    change (∑ i ∈ t, w i x • L i x) + D x =
      ∑ i ∈ t, w i x • (L i x + D x)
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      hx.1, one_smul]
  have hv := good_sum P H g a t (fun i => w i a) A T good
  rw [near.self_of_nhds.1] at hv
  exact good_congr P H g hv (near.mono fun _ h => h.2) hT

/-- K is the real symplectic splitting and M represents its prescribed
translation. The equations express the quotient Dolbeault component,
the equality of translated (1,0) vectors, smoothness, right inversion,
the actual vertical brackets, preservation of ω and lifting against
arbitrary smooth antiholomorphic vertical germs. -/
def ChartSolution (theta : Forms P) (K M : Family B F X) : Prop :=
  (∀ x b,
    H.op x b = barClass P x (M x b) (M x (Complex.I • b)) ∧
    pairAt x (M x b) (-(M x (Complex.I • b))) =
      pairAt x (K x b) (-(K x (Complex.I • b))) + (theta x b).val) ∧
  (∀ a b, baseDifferential P a (K a b) = b ∧
    RegularAt a (sample P.f K a b) ∧ RegularAt a (sample P.f M a b)) ∧
  (∀ a b (U : ∀ x, Fiber P x),
    RegularAt a (verticalField P U) → RegularAt a (verticalField P (turn P U)) →
    inc P a (br P H a (sample P.f K a b) U) =
      tangentBracket a (sample P.f K a b) (verticalField P U)) ∧
  (∀ a b (U W : ∀ x, Fiber P x),
    RegularAt a (verticalField P U) → RegularAt a (verticalField P (turn P U)) →
    RegularAt a (verticalField P W) → RegularAt a (verticalField P (turn P W)) →
    fderiv ℝ (metricEntry P g a (turn P U) W) (center (B × F) a) (K a b) -
      omegaValue P g a (br P H a (sample P.f K a b) U) (W a) -
      omegaValue P g a (U a) (br P H a (sample P.f K a b) W) = 0) ∧
  (∀ a b, LiftOnGerms P a (sample P.f M a b)
    (sample P.f M a (Complex.I • b)))

private theorem chartSolution_of_good
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (theta : Forms P) (K : Family B F X)
    (hK : ∀ a, GoodAt P H g a 1 K (K + displacement P theta)) :
    ChartSolution P H g theta K (K + displacement P theta) := by
  have hb : FixedBar P H K := by
    intro a b
    simpa only [one_smul] using (hK a).bar b
  have hr : ∀ a b, baseDifferential P a (K a b) = b :=
    fixedBar_right P H K hb
  have hs : FamilySmooth P.f K := fun a b => (hK a).smooth b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x b
    have h := translated_components P K theta x b
    exact ⟨(h.1.trans (hb x b)).symm, h.2⟩
  · intro a b
    exact ⟨hr a b, hs a b, (hK a).translated b⟩
  · intro a b U hu hju
    exact bracket_lift P H K hr hs a b U ⟨hu, hju⟩
  · intro a b U W hu hju hw hjw
    have h := (hK a).symplectic b U W ⟨hu, hju⟩ ⟨hw, hjw⟩
    rw [lie_formula P H g hsym hJ, (sample_in_chart P K a b).1] at h
    exact h
  · intro a b
    exact (lift_on_germs_iff P a _ _).mpr ((hK a).lifting b)

/-- Equivalence with the actual solution set of Lemma 6.8. The real
part of the translated complex vector determines M, after which the
quotient equality recovers the original Dolbeault operator of K. -/
theorem solution_iff_chartSolution
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (K : Family B F X) :
    K ∈ solutions P H g theta ↔ ∃ M : Family B F X, ChartSolution P H g theta K M := by
  constructor
  · rintro ⟨hb, hs, _, hp, ht⟩
    refine ⟨K + displacement P theta, chartSolution_of_good P H g hsym hJ theta K ?_⟩
    intro a
    refine ⟨fun b => hs a b,
      fun b => LiftConstruction.regular_add (hs a b) (htheta a b), ?_, ?_, ?_⟩
    · intro b
      rw [one_smul]
      exact hb a b
    · intro b U W hu hw
      exact hp a b U W hu hw
    · intro b U hu
      exact (lift_test_iff P a _ _ U).mp (ht a b U hu)
  · rintro ⟨M, hc, hs, _, hp, ht⟩
    have hm : M = K + displacement P theta := by
      funext a
      apply LinearMap.ext
      intro b
      exact congrArg vr ((hc a b).2.trans (translated_components P K theta a b).2.symm)
    subst M
    have hb : FixedBar P H K := by
      intro a b
      exact (translated_components P K theta a b).1.symm.trans (hc a b).1.symm
    refine ⟨hb, (fun a b => (hs a b).2.1), fixedBar_right P H K hb, ?_, ?_⟩
    · intro a b U W hu hw
      change lieOmega P H g a (sample P.f K a b) U W = 0
      rw [lie_formula P H g hsym hJ, (sample_in_chart P K a b).1]
      exact hp a b U W hu.1 hu.2 hw.1 hw.2
    · intro a b U hu
      exact (lift_test_iff P a _ _ U).mpr
        ((lift_on_germs_iff P a _ _).mp (ht a b) U hu)

/-- The local construction and patching use only the displayed
Hermitian identities from the metric. No lifting assumption on H is
needed for this stronger intermediate assertion. -/
theorem exists_chartSolution
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (atlas : HasTwistedSymplecticAtlas P H g theta) :
    ∃ K M : Family B F X, ChartSolution P H g theta K M := by
  classical
  obtain ⟨Ω, hΩ, h⟩ := atlas
  let O (s : S) := Classical.choose (h s)
  have hO (s : S) : s ∈ O s := (Classical.choose_spec (h s)).1
  let C (s : S) : SymplecticProduct P g Ω (O s) :=
    Classical.choose (Classical.choose_spec (h s)).2
  have hC (s : S) := Classical.choose_spec (Classical.choose_spec (h s)).2
  let W (s : S) : CoefficientWriting P H g (O s) (C s).horizontal :=
    writingOfNormalized P H g hsym hJ (C s).opened (Classical.choice (hC s).1)
  let L (s : S) : Family B F X := (C s).horizontal + correction P (W s)
  have localGood (s : S) (a : X) (ha : P.f a ∈ O s) :
      GoodAt P H g a 1 (L s) (L s + displacement P theta) := by
    have hl (x : X) (hx : P.f x ∈ O s) :=
      (projected_lifting_iff P x ((C s).horizontal + displacement P theta)).mp
        ((hC s).2 x hx)
    exact corrected_product P H g hsym hJ hΩ (C s) (W s) theta htheta hl a ha
  obtain ⟨K, hK⟩ : ∃ K : Family B F X, ∀ a,
      GoodAt P H g a 1 K (K + displacement P theta) := by
    by_cases hx : Nonempty X
    · let x := Classical.choice hx
      let y := ((C (P.f x)).triv x).2
      letI : IsManifold 𝓘(ℝ, B) ∞ S :=
        real_manifold_of_products P g Ω O C hO y
      exact partition_gluing P H g O (fun i => (C i).opened) hO
        L (displacement P theta) localGood
    · exact ⟨0, fun a => (hx ⟨a⟩).elim⟩
  exact ⟨K, K + displacement P theta,
    chartSolution_of_good P H g hsym hJ theta K hK⟩

/-- Proposition 6.9. The symplectic atlas and the smooth decompositions
of its Dolbeault differences into real holomorphic Killing fields give
a symplectic connection inducing H whose translated (1,0) operator
satisfies the lifting condition. The standing Dolbeault lifting
hypothesis from Lemma 6.8 is retained in the statement. -/
theorem exists_twistedSymplecticConnection_onQuotient
    (hbar : DolbeaultCondition P H) (G : Kahler P H g)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (atlas : HasTwistedSymplecticAtlas P H g theta) :
    ∃ K ∈ solutions P H g theta,
      ∀ a, LiftOnQuotient P a (K + displacement P theta) ∧
        LiftOnLocalSections P a (K + displacement P theta) := by
  have hsym : ∀ a (v w : Fiber P a), g a v w = g a w v :=
    fun a v w => G.symmetric a v w
  have hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w) :=
    fun a v w => G.skewJ a v w
  obtain ⟨K, hK⟩ := exists_chartSolution P H g hsym hJ theta htheta atlas
  have sol := (solution_iff_chartSolution P H g hsym hJ theta htheta K).mpr hK
  refine ⟨K, sol, ?_⟩
  obtain ⟨_, hs, _, _, ht⟩ := sol
  have hM : FamilySmooth P.f (K + displacement P theta) :=
    fun a b => LiftConstruction.regular_add (hs a b) (htheta a b)
  have hq := (liftCondition_iff_all_representatives P H hbar
    (K + displacement P theta) hM).mp ht
  intro a
  exact ⟨hq a, (localSections_iff_quotient P H hbar a
    (K + displacement P theta) (hM a)).mpr (hq a)⟩

/-- Proposition 6.9 in the exact solution space of Lemma 6.8.
The constructed real symplectic splitting has Dolbeault component H.
Its translated (1,0) component satisfies the lifting condition, including
the universal representative formulation proved above. -/
theorem exists_twistedSymplecticConnection
    (hbar : DolbeaultCondition P H) (G : Kahler P H g)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (atlas : HasTwistedSymplecticAtlas P H g theta) :
    (solutions P H g theta).Nonempty := by
  obtain ⟨K, hK, _⟩ :=
    exists_twistedSymplecticConnection_onQuotient P H g hbar G theta htheta atlas
  exact ⟨K, hK⟩

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts
