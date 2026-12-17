import ComplexFiberBundle.Geometry.HodgeVariation.FlatHiggsEquation

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
open Siu

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable (S G : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [Group G.carrier]
    {D : Type u} [TopologicalSpace D] (π : D → S.carrier)
    {Δ : Type*} [SMul Δ D] (M : Δ → G.carrier)

/-- In a flat sheet, the (0,1) coefficient is the negative of the
antilinear part. The Higgs field is the linear part. -/
def bar (A : S.model → S.model →L[ℝ] G.model) (x v z : S.model) : G.model :=
  -coeff01 (A (x+z) v) (A (x+z) (Complex.I • v))

def theta (A : S.model → S.model →L[ℝ] G.model) (x v z : S.model) : G.model :=
  coeff10 (A (x+z) v) (A (x+z) (Complex.I • v))

def Equations (A : S.model → S.model →L[ℝ] G.model) (x : S.model) : Prop :=
  let B := bar S G A x
  let T := theta S G A x
  ContDiffAt ℝ ∞ A x ∧ (∀ u v, principal02 S G B u v = 0) ∧
    (∀ u v, principal11 S G B T u v = 0) ∧
    (∀ u v, algebraBracket (unitProduct G) (T u 0) (T v 0) = 0)

omit [IsScalarTower ℝ ℂ S.model] [IsScalarTower ℝ ℂ G.model] in
theorem equations_congr {A A' : S.model → S.model →L[ℝ] G.model} {x : S.model}
    (h : A =ᶠ[𝓝 x] A') (he : Equations S G A' x) : Equations S G A x := by
  have heq : ∀ᶠ z in 𝓝 (0 : S.model), A (x+z) = A' (x+z) := by
    have ht : Tendsto (fun z => x+z) (𝓝 (0:S.model)) (𝓝 x) := by
      have t : Tendsto (fun z => x+z) (𝓝 (0:S.model)) (𝓝 (x+0)) :=
        (continuous_const.add continuous_id : Continuous (fun z : S.model => x+z)).tendsto 0
      rwa [add_zero] at t
    exact ht.eventually h
  have hb (v : S.model) : bar S G A x v =ᶠ[𝓝 0] bar S G A' x v := by
    filter_upwards [heq] with z hz
    rw [bar,bar,hz]
  have ht (v : S.model) : theta S G A x v =ᶠ[𝓝 0] theta S G A' x v := by
    filter_upwards [heq] with z hz
    rw [theta,theta,hz]
  refine ⟨he.1.congr_of_eventuallyEq h,?_,?_,?_⟩
  · intro u v
    unfold principal02 delta
    rw [(hb u).fderiv_eq (𝕜:=ℝ),(hb v).fderiv_eq (𝕜:=ℝ),
      (hb u).self_of_nhds,(hb v).self_of_nhds]
    exact he.2.1 u v
  · intro u v
    unfold principal11 delta
    rw [(ht u).fderiv_eq (𝕜:=ℝ),(hb v).self_of_nhds,(ht u).self_of_nhds]
    exact he.2.2.1 u v
  · intro u v
    rw [(ht u).self_of_nhds,(ht v).self_of_nhds]
    exact he.2.2.2 u v

abbrev Field (S G : ComplexManifold.{u}) [NormedSpace ℝ S.model] [NormedSpace ℝ G.model]
    (D : Type u) := S.carrier → (S.model → D) → S.model → S.model →L[ℝ] G.model

/-- A form agrees with every harmonic reduction in every flat sheet,
even if the compact real form, Kähler metric and unitary lift vary. -/
def ReadsAll (A : Field S G D) : Prop :=
  ∀ (K : Subgroup G.carrier) (X : Submodule ℝ G.model)
    [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K],
    IsCompact (K : Set G.carrier) →
    ∀ split : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2),
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype →
    ∀ om : S.carrier → Bil S.model, IsKahler om →
    ∀ f : D → G.carrier ⧸ K, harmonicOnQuotient S G π om K f →
    (∀ (γ : Δ) d, f (γ • d) = M γ • f d) →
    ∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target, ∀ τ : S.model → D,
      LiftGerm π p x τ → ∀ a : S.model → G.carrier,
      ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a x →
      (∀ᶠ z in 𝓝 x, (QuotientGroup.mk (a z) : G.carrier ⧸ K) = f (τ z)) →
      A p τ x = localAlpha G K X split a x

def IsHiggsField (A : Field S G D) : Prop :=
  (∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target,
    (∃ τ, LiftGerm π p x τ) ∧
    ∀ τ, LiftGerm π p x τ → Equations S G (A p τ) x) ∧
  ∀ p q : S.carrier, ∀ x ∈ (chartAt S.model p).target,
    (chartAt S.model p).symm x ∈ (chartAt S.model q).source →
    ∀ τ σ, LiftGerm π p x τ → LiftGerm π q (transition p q x) σ →
    ∃ γ : Δ, (∀ᶠ z in 𝓝 x, τ z = γ • σ (transition p q z)) ∧
      ∀ v, A p τ x v = localAd G (M γ)
        (A q σ (transition p q x) (fderiv ℝ (transition p q) x v))

variable [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    [ConnectedSpace G.carrier] [CompactSpace S.carrier] [ContinuousConstSMul Δ D]

/-- Construct the form from actual harmonic maps and check the equations,
descent, and uniqueness on all genuine germs. -/
theorem assembleField
    (hG : IsComplexReductive G.model G.carrier)
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (X : Submodule ℝ G.model) [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (split : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ (γ : Δ) d, π (γ • d) = π d)
    (htrans : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    {om : S.carrier → Bil S.model} (hom : IsKahler om)
    {f : D → G.carrier ⧸ K} (hf : harmonicOnQuotient S G π om K f)
    (hfv : ∀ (γ : Δ) d, f (γ • d) = M γ • f d) :
    ∃ A : Field S G D,
      ReadsAll S G π M A ∧ IsHiggsField S G π M A ∧
      ∀ B : Field S G D, ReadsAll S G π M B →
        ∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target,
          ∀ τ, LiftGerm π p x τ → A p τ x = B p τ x := by
  classical
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have rep (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target)
      (τ : S.model → D) (ht : LiftGerm π p x τ) :=
    smooth_representative S G hc (LiftedSource.base_smooth (S := S) hom)
      (fun _ _ _ => rfl) hf hx ht
  let A : Field S G D := fun p τ x =>
    if h : x ∈ (chartAt S.model p).target ∧ LiftGerm π p x τ then
      localAlpha G K X split (rep p x h.1 τ h.2).choose x
    else 0
  have allA : ReadsAll S G π M A := by
    intro K' X' c' l' hk' split' hi' om' hom' f' hf' hfv' p x hx τ ht b hb eb
    let a := (rep p x hx τ ht).choose
    obtain ⟨ha,ea⟩ := (rep p x hx τ ht).choose_spec
    unfold A
    rw [dite_eq_left (show x ∈ (chartAt S.model p).target ∧ LiftGerm π p x τ from ⟨hx,ht⟩)]
    exact quotient_alpha_independent S G K X split hi hc hs hπ htrans M hom hf hfv
      hG hK K' hk' X' split' hi' hom' hf' hfv' hx ht ha.self_of_nhds hb ea eb
  refine ⟨A,allA,⟨?_,?_⟩,?_⟩
  · intro p x hx
    refine ⟨existsLiftGerm hc hs p hx,?_⟩
    intro τ ht
    obtain ⟨a,ha,ea⟩ := rep p x hx τ ht
    have eq : A p τ =ᶠ[𝓝 x] localAlpha G K X split a := by
      unfold LiftGerm at ht
      filter_upwards [ha,ht.eventually_nhds,ea.eventually_nhds,
        (chartAt S.model p).open_target.mem_nhds hx] with y hy hy' ey hyx
      exact allA K X hK split hi om hom f hf hfv p y hyx τ hy' a hy ey
    have h := flatHiggsEquation G K X split S a x hG hK hi hc hs hπ htrans M hom hf hfv
      hx ht ha ea
    exact equations_congr S G eq ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  · intro p q x hx hq τ σ ht ht'
    have htx : transition p q x ∈ (chartAt S.model q).target :=
      (chartAt S.model q).map_source hq
    obtain ⟨a,ha,ea⟩ := rep p x hx τ ht
    obtain ⟨b,hb,eb⟩ := rep q _ htx σ ht'
    obtain ⟨γ,hγ,he⟩ := reductionOverlap S G K X split hi hG hK hc hπ htrans M hfv
      hx hq ht ht' ha.self_of_nhds hb.self_of_nhds ea eb
    refine ⟨γ,hγ,?_⟩
    rw [allA K X hK split hi om hom f hf hfv p x hx τ ht a ha.self_of_nhds ea,
      allA K X hK split hi om hom f hf hfv q _ htx σ ht' b hb.self_of_nhds eb]
    exact he
  · intro B hB p x hx τ ht
    obtain ⟨a,ha,ea⟩ := rep p x hx τ ht
    rw [allA K X hK split hi om hom f hf hfv p x hx τ ht a ha.self_of_nhds ea,
      hB K X hK split hi om hom f hf hfv p x hx τ ht a ha.self_of_nhds ea]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
end
