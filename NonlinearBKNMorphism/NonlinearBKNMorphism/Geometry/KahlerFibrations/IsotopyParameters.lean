import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedKillingPotentials
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothTimeFlow

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The equations for the polarized transport along one time-dependent family.
The primitive is used to compare the generators without choosing a gauge
for its additive constants. -/
structure TransportAt (H : LineAtlas n Y ι) (η : ℝ → Forms n Y)
    (V : ℝ → Patch n Y → Coord n → Coord n) (a : ℝ → Bihol n Y) : Prop where
  pullback : ∀ t ∈ Icc (0:ℝ) 1, pull (a t) (η t) = η 0
  lift : ∀ t ∈ Icc (0:ℝ) 1, ∃ L, HolLift H (a t) L
  imag : ∀ t ∈ Icc (0:ℝ) 1, ∃ Z : holFields (Coord n) Y,
    PolarizedKilling.Infinitesimal H (η t) Z ∧
    ∀ c : Patch n Y, ∀ x ∈ c.dom, V t c x = Complex.I • patchField Z c x
  potential : ∃ u : ℝ → Y → ℝ, ∀ t ∈ Icc (0:ℝ) 1,
    SmoothPotential (n := n) (u t) ∧
    (∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
      fderiv ℝ (u t ∘ c.param) x v = η t c x (Complex.I • V t c x) v) ∧
    (∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      HasDerivWithinAt (fun s => η s c x v w) (2 * ddc (u t) c x v w) (Icc 0 1) t)

/-- A family of transports in a parameter chart. -/
structure ChartTransport (H : LineAtlas n Y ι) (U : Set E)
    (η : E → ℝ → Forms n Y)
    (V : E → ℝ → Patch n Y → Coord n → Coord n)
    (a : E → ℝ → Bihol n Y) : Prop where
  field : ∃ D, SmoothHolomorphicField U D V
  flow : SmoothIsotopy U V a
  eqns : ∀ b ∈ U, TransportAt H (η b) (V b) (a b)

variable {H : LineAtlas n Y ι} {U : Set E}
  {V W : E → ℝ → Patch n Y → Coord n → Coord n}
  {a a' : E → ℝ → Bihol n Y}

/-- Uniqueness of the spatial differential of a real Kähler potential. -/
def GradientUniqueness (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] : Prop :=
  ∀ {Ω : Forms n Y}, Kahler Ω → ∀ u v : Y → ℝ,
    SmoothPotential (n := n) u → SmoothPotential (n := n) v →
    (∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ a b, ddc u c x a b = ddc v c x a b) →
    ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ a,
      fderiv ℝ (u ∘ c.param) x a = fderiv ℝ (v ∘ c.param) x a

theorem TransportAt.velocity_unique
    {η : ℝ → Forms n Y} {P Q : ℝ → Patch n Y → Coord n → Coord n}
    {f g : ℝ → Bihol n Y}
    (hp : TransportAt H η P f) (hq : TransportAt H η Q g)
    (hgrad : GradientUniqueness n Y)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hk : Kahler (η t))
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    P t c x = Q t c x := by
  obtain ⟨u,hu⟩ := hp.potential
  obtain ⟨v,hv⟩ := hq.potential
  have he (d : Patch n Y) (z : Coord n) (hz : z ∈ d.dom) (a b : Coord n) :
      ddc (u t) d z a b = ddc (v t) d z a b := by
    have hu' := (hu t ht).2.2 d z hz a b
    have hv' := (hv t ht).2.2 d z hz a b
    have h0 : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((hu'.derivWithin h0).symm.trans (hv'.derivWithin h0))
  have h (a : Coord n) := hgrad hk (u t) (v t) (hu t ht).1 (hv t ht).1 he c x hx a
  have hz : Complex.I • P t c x = Complex.I • Q t c x := by
    by_contra hn
    let w := Complex.I • P t c x - Complex.I • Q t c x
    have hw := ((hk.1 c).2.2 x hx).2.2.1 w (sub_ne_zero.mpr hn)
    have heq := h (Complex.I • w)
    rw [(hu t ht).2.1 c x hx,(hv t ht).2.1 c x hx] at heq
    rw [show w = Complex.I • P t c x - Complex.I • Q t c x from rfl,map_sub,sub_apply,heq,sub_self] at hw
    exact (lt_irrefl _ hw)
  exact smul_right_injective _ Complex.I_ne_zero hz

omit [BorelSpace Y] in
private lemma smooth_change (ha : SmoothIsotopy U V a)
    (hV : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ c : Patch n Y, ∀ z ∈ c.dom,
      W b t c z = V b t c z)
    (he : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, (a' b t).e y = (a b t).e y) :
    SmoothIsotopy U W a' := by
  refine ⟨fun b hb y => (he b hb 0 ⟨le_rfl,zero_le_one⟩ y).trans (ha.zero b hb y),?_,?_,?_⟩
  · rintro ⟨⟨b,t⟩,y⟩ ⟨⟨hb,ht⟩,hy⟩
    apply (ha.continuous ((b,t),y) ⟨⟨hb,ht⟩,hy⟩).congr_of_eventuallyEq _ (he b hb t ht y)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact he _ hp.1.1 _ hp.1.2 _
  · intro c d
    apply ContDiffOn.congr ((ha.smooth c d).mono ?_)
    · exact fun p hp => congrArg (reader d) (he _ hp.1 _ hp.2.1 _)
    · intro p hp
      refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
      rw [← he _ hp.1 _ hp.2.1]
      exact hp.2.2.2
  · intro b hb t ht c y hy
    rw [hV b hb t ht _ _ (readSpec c hy).1,he b hb t ht]
    rw [he b hb t ht] at hy
    apply (ha.velocity b hb t ht c y hy).congr_of_eventuallyEq _
      (congrArg (reader c) (he b hb t ht y))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact congrArg (reader c) (he b hb s hs y)

variable [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {B Λ : Type*}

/-- The parameter maps need only cover B. The form fixes the velocity
on every spatial chart. ODE uniqueness then identifies the curves at all
overlaps, including both endpoints of the time interval. -/
theorem glue_parameters (η : B → ℝ → Forms n Y) (p : Λ → E → B) (U : Λ → Set E)
    (cover : ∀ b, ∃ i x, x ∈ U i ∧ p i x = b)
    (hk : ∀ b t, t ∈ Icc (0:ℝ) 1 → Kahler (η b t))
    (hgrad : GradientUniqueness n Y)
    (hsol : ∀ i, ∃ V a, ChartTransport H (U i) (η ∘ p i) V a) :
    ∃ (V : B → ℝ → Patch n Y → Coord n → Coord n) (a : B → ℝ → Bihol n Y),
      (∀ i, SmoothIsotopy (U i) (V ∘ p i) (a ∘ p i)) ∧
      (∀ b, TransportAt H (η b) (V b) (a b)) ∧
      (∀ b, ∀ y, (a b 0).e y = y) := by
  classical
  choose j x hx hj using cover
  choose W f ht using hsol
  let V := fun b => W (j b) (x b)
  let a := fun b => f (j b) (x b)
  have htr (b : B) : TransportAt H (η b) (V b) (a b) := by
    have h := (ht (j b)).eqns (x b) (hx b)
    rw [Function.comp_apply,hj] at h
    exact h
  have ha0 (b : B) (y : Y) : (a b 0).e y = y :=
    (ht (j b)).flow.zero _ (hx b) y
  refine ⟨V,a,?_,htr,ha0⟩
  intro i
  have hv (z) (hz : z ∈ U i) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
      (c : Patch n Y) (u) (hu : u ∈ c.dom) :
      V (p i z) s c u = W i z s c u :=
    (htr _).velocity_unique ((ht i).eqns _ hz) hgrad hs (hk _ _ hs) c u hu
  apply smooth_change (ht i).flow hv
  intro z hz t hs y
  obtain ⟨D,hD⟩ := (ht i).field
  let b := p i z
  let g := fun s => (a b s).e y
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := (ht (j b)).flow.curve (hx b) y
  have hvel (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) (d : Patch n Y) (hd : g s ∈ chartSet d) :
      HasDerivWithinAt (fun r => reader d (g r))
        (W i z s d (reader d (g s))) (Icc 0 1) s := by
    rw [← hv z hz s hs' d _ (readSpec d hd).1]
    exact (ht (j b)).flow.velocity _ (hx b) _ hs' d y hd
  have he := (ht i).flow.unique hD hz g hg hvel t hs
  rw [show g 0 = y from ha0 b y] at he
  exact he.symm

/-- Specialization to an actual parameter manifold with its preferred charts. -/
theorem glue_manifold [TopologicalSpace B] [ChartedSpace E B]
    (η : B → ℝ → Forms n Y)
    (hk : ∀ b t, t ∈ Icc (0:ℝ) 1 → Kahler (η b t))
    (hgrad : GradientUniqueness n Y)
    (hsol : ∀ b : B, ∃ V a, ChartTransport H (chartAt E b).target
      (η ∘ (chartAt E b).symm) V a) :
    ∃ (V : B → ℝ → Patch n Y → Coord n → Coord n) (a : B → ℝ → Bihol n Y),
      (∀ b : B, SmoothIsotopy (chartAt E b).target
        (V ∘ (chartAt E b).symm) (a ∘ (chartAt E b).symm)) ∧
      (∀ b, TransportAt H (η b) (V b) (a b)) ∧
      (∀ b, ∀ y, (a b 0).e y = y) := by
  apply glue_parameters η (fun b : B => (chartAt E b).symm) (fun b => (chartAt E b).target)
    _ hk hgrad hsol
  intro b
  exact ⟨b, chartAt E b b, (chartAt E b).map_source (mem_chart_source E b),
    (chartAt E b).left_inv (mem_chart_source E b)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
