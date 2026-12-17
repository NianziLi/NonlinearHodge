import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicActionQuotientAtlas
import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteEvaluationsForVerticalFields

/-!
Li–Sheng, arXiv 2602.13838v3, §3.1, Corollary 3.8, source line 1246.
This is the effective quotient step in the proof. The imported quotient
atlas constructs the transverse charts using finite orbit differentials
and coset coordinates. Its construction works even without the dimension
bound on holFields, the space H⁰(Y,TY), which we retain here.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace NzLean.HolomorphicConnections

open OrbitTest CosetChart QuotientCharts

namespace HolomorphicEffectiveActionQuotient

universe u

/-- Holomorphic local right inverses around every point of the base.
Unlike LocalSections, this condition does not prescribe the lift of the
center of the neighborhood. -/
def HasLocalHolomorphicSections (E A : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {G Q : Type*} [TopologicalSpace G] [ChartedSpace E G]
    [TopologicalSpace Q] [ChartedSpace A Q] (q : G → Q) : Prop :=
  ∀ z : Q, ∃ (U : Set Q) (s : Q → G), IsOpen U ∧ z ∈ U ∧
    ∀ w ∈ U, q (s w) = w ∧ ContinuousAt s w ∧
      DifferentiableAt ℂ (localMap A E s w) 0

/-- In the source atlas choose a local section. In the target atlas
compose that section with the projection. The resulting map agrees
locally with the identity. -/
private theorem holomorphicIdentity
    {E A B G Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace G] [ChartedSpace E G]
    [TopologicalSpace Q] [ChartedSpace A Q] [ChartedSpace B Q]
    {q : G → Q}
    (hs : HasLocalHolomorphicSections E A q)
    (hq : ChartDiff E B q) :
    ChartDiff A B (id : Q → Q) := by
  refine ⟨continuous_id, ?_⟩
  intro z
  obtain ⟨U, s, ho, hz, h⟩ := hs z
  obtain ⟨he, hc, hd⟩ := h z hz
  have ht : Tendsto s (𝓝 z) (𝓝 (s z)) := hc
  have hu : ∀ᶠ v in 𝓝 (0 : A), uncoord A z v ∈ U :=
    (uncoord_tendsto A z) (ho.mem_nhds hz)
  have hw : ∀ᶠ v in 𝓝 (0 : A),
      s (uncoord A z v) ∈ (chartAt E (s z)).source :=
    (ht.comp (uncoord_tendsto A z))
      ((chartAt E (s z)).open_source.mem_nhds (mem_chart_source E (s z)))
  have hzero : localMap A E s z 0 = 0 := by
    unfold localMap coord
    rw [uncoord_zero, sub_self]
  have dq : DifferentiableAt ℂ (localMap E B q (s z))
      (localMap A E s z 0) := by
    rw [hzero]
    exact hq.2 (s z)
  have heq : localMap A B (id : Q → Q) z =ᶠ[𝓝 (0 : A)]
      (localMap E B q (s z)) ∘ (localMap A E s z) := by
    refine (hu.and hw).mono ?_
    intro v hv
    change coord B z (uncoord A z v) =
      coord B (q (s z)) (q (uncoord E (s z)
        (coord E (s z) (s (uncoord A z v)))))
    rw [uncoord_coord E (s z) hv.2, he, (h _ hv.1).1]
  exact (dq.comp (0 : A) hd).congr_of_eventuallyEq heq

/-- The effective group carries the quotient topology and a unique
complex Lie group structure making the projection holomorphic with
local holomorphic sections. Uniqueness is expressed by holomorphicity
of the identity in both directions for every competing complex atlas,
allowing a different finite-dimensional model. The quotient action is
jointly holomorphic and faithful. -/
theorem existsUniqueEffectiveQuotient
    {E V G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) 1 G]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    [MulAction G Y]
    [FiniteDimensional ℂ ↥(FiniteEvaluationsForVerticalFields.holFields V Y)]
    (hG : HolomorphicPair E E E (fun (a b : G) => a * b) ∧
      ChartDiff E E (fun a : G => a⁻¹))
    (hY : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    let N := ineffective G Y
    let r := Module.finrank ℂ E - Module.finrank ℂ ↥(commonKernel E V G Y 1)
    let A := Fin r → ℂ
    ∃ hn : N.Normal,
      letI : N.Normal := hn
      let Q := G ⧸ N
      let q : G →* Q := QuotientGroup.mk' N
      IsClosed (N : Set G) ∧ Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
      IsTopologicalGroup Q ∧ T2Space Q ∧
      (SecondCountableTopology G → SecondCountableTopology Q) ∧
      ∃ (C : ChartedSpace A Q) (act : MulAction Q Y),
        letI : ChartedSpace A Q := C
        letI : MulAction Q Y := act
        ∃ hM : IsManifold 𝓘(ℂ, A) 1 Q,
          letI : IsManifold 𝓘(ℂ, A) 1 Q := hM
          (HolomorphicPair A A A (fun (a b : Q) => a * b) ∧
            ChartDiff A A (fun a : Q => a⁻¹)) ∧
          ChartDiff E A q ∧ LocalSections E A q ∧
          (∀ (g : G) (y : Y), q g • y = g • y) ∧
          FaithfulSMul Q Y ∧
          HolomorphicPair A V V (fun (a : Q) (y : Y) => a • y) ∧
          ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B]
            [FiniteDimensional ℂ B] [ChartedSpace B Q]
            [IsManifold 𝓘(ℂ, B) 1 Q],
            ChartDiff E B q → HasLocalHolomorphicSections E B q →
            ChartDiff A B (id : Q → Q) ∧ ChartDiff B A (id : Q → Q) := by
  let N := ineffective G Y
  let r := Module.finrank ℂ E - Module.finrank ℂ ↥(commonKernel E V G Y 1)
  let A := Fin r → ℂ
  obtain ⟨hn, hclosed, hc, ho, hsur, ht, hT2, hcount,
      C, act, hM, hgroup, hq, hl, _, ha, hhol, _⟩ :=
    holomorphicActionQuotientAtlas (E := E) (V := V) (G := G) (Y := Y) hG hY
  letI : N.Normal := hn
  let Q := G ⧸ N
  let q : G →* Q := QuotientGroup.mk' N
  letI : ChartedSpace A Q := C
  letI : MulAction Q Y := act
  letI : IsManifold 𝓘(ℂ, A) 1 Q := hM
  have hs : HasLocalHolomorphicSections E A q := by
    intro z
    obtain ⟨g, rfl⟩ := hsur z
    obtain ⟨U, s, hU, hz, _, h⟩ := hl g
    exact ⟨U, s, hU, hz, h⟩
  have faithful : FaithfulSMul Q Y := by
    constructor
    intro a b hab
    obtain ⟨g, rfl⟩ := hsur a
    obtain ⟨k, rfl⟩ := hsur b
    have he : ∀ y : Y, g • y = k • y :=
      fun y => (ha g y).symm.trans ((hab y).trans (ha k y))
    have hfix : ∀ y : Y, (g⁻¹ * k) • y = y := by
      intro y
      rw [mul_smul, ← he y, inv_smul_smul]
    change (g : G ⧸ N) = (k : G ⧸ N)
    rw [QuotientGroup.eq]
    first
    | exact hfix
    | change (MulAction.toPermHom G Y) (g⁻¹ * k) = 1
      exact Equiv.ext hfix
    | simpa [N, ineffective] using hfix
  refine ⟨hn, hclosed, hc, ho, hsur, ht, hT2, hcount,
    C, act, hM, hgroup, hq, hl, ha, faithful, hhol, ?_⟩
  intro B nB vB dB D hD hqB hsB
  exact ⟨holomorphicIdentity hs hqB, holomorphicIdentity hsB hq⟩

end HolomorphicEffectiveActionQuotient

end NzLean.HolomorphicConnections
