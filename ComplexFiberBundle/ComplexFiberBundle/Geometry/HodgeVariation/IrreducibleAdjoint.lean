import ComplexFiberBundle.Geometry.HodgeVariation.MovingCartanRays
import ComplexFiberBundle.Geometry.HodgeVariation.FlatGermMonodromy
import Mathlib.Analysis.Complex.Liouville
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Set
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}

open private line_sum from ComplexFiberBundle.Geometry.HodgeVariation.CartanCocharacter

omit [ConnectedSpace G] in
private theorem entire_orbit (c : ExpChart G E) (X Y : E) :
    Differentiable ℂ (fun z : ℂ => c.Ad (c.exp (z • X)) Y) := by
  intro z
  let W := c.Ad (c.exp (z • X)) Y
  let p (w : ℂ) := (w-z) • X
  have hp : DifferentiableAt ℂ p z := by unfold p; fun_prop
  have he : p z = 0 := by simp [p]
  have ho : DifferentiableAt ℂ (fun u => c.Ad (c.exp u) W) (p z) := by
    rw [he]
    exact (adRegular c).clm_apply (differentiableAt_const W)
  refine (ho.comp z hp).congr_of_eventuallyEq ?_
  filter_upwards with w
  change _ = c.Ad (c.exp ((w-z) • X)) (c.Ad (c.exp (z • X)) Y)
  rw [← adMul c,← line_sum c,sub_add_cancel]

/-- The no-proper-parabolic condition bounds all centralizing elements
in one compact sublevel set. -/
theorem Gauge.centralizer_bound (D : Gauge c K h) (ss : SemisimpleGroup G)
    (L : LieCharts G) (hl : CompatibleExponential c L)
    {Γ : Type*} [Group Γ] (ρ : Γ →* G)
    (irred : ∀ χ : ℂ → G, Cocharacter L χ → (∃ g, ¬ InParabolic χ g) →
      ¬ ∀ γ, InParabolic χ (ρ γ)) :
    ∃ R : ℝ, ∀ y : G, (∀ γ, ρ γ * y = y * ρ γ) → D.F y ≤ R := by
  by_contra! hn
  choose x hx ht using fun n : ℕ => hn n
  obtain ⟨R,hR⟩ := D.irreducibleBound ss L hl ρ irred (fun _ => ρ)
    (fun _ => tendsto_const_nhds) x (fun γ => ⟨D.F (ρ γ),fun n => by
      rw [mul_assoc,hx n γ,inv_mul_cancel_left]⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  exact (hR n).not_gt (hn.trans (ht n))

/-- For an irreducible semisimple representation the full complex line
exponentiating an invariant vector lies in a compact set. Liouville's
theorem applied to each adjoint orbit then kills its infinitesimal action. -/
theorem Gauge.adjoint_fixed_zero (D : Gauge c K h) (ss : SemisimpleGroup G)
    (L : LieCharts G) (hl : CompatibleExponential c L)
    {Γ : Type*} [Group Γ] (ρ : Γ →* G)
    (irred : ∀ χ : ℂ → G, Cocharacter L χ → (∃ g, ¬ InParabolic χ g) →
      ¬ ∀ γ, InParabolic χ (ρ γ))
    (X : E) (hx : ∀ γ, c.Ad (ρ γ) X = X) : X = 0 := by
  obtain ⟨R,hR⟩ := D.centralizer_bound ss L hl ρ irred
  have he (z : ℂ) : D.F (c.exp (z • X)) ≤ R := by
    apply hR
    intro γ
    have e := expAd c (ρ γ) (z • X)
    rw [map_smul,hx] at e
    exact mul_inv_eq_iff_eq_mul.mp e.symm
  apply ad_zero c ss
  intro Y
  let f (z : ℂ) := c.Ad (c.exp (z • X)) Y
  have hc : Continuous (fun g => c.Ad g Y) :=
    (adContinuous c).clm_apply continuous_const
  have hb : Bornology.IsBounded (range f) := by
    apply ((D.compactSublevel R).image hc).isBounded.subset
    rintro _ ⟨z,rfl⟩
    exact ⟨_,he z,rfl⟩
  have ht : (fun t : ℝ => c.Ad (c.exp (t • X)) Y) = fun _ => f 0 := by
    funext t
    have het : (t : ℂ) • X = t • X := by
      calc
        _ = (t • (1:ℂ)) • X := by rw [Complex.real_smul,mul_one]
        _ = t • X := by rw [smul_assoc,one_smul]
    rw [← het]
    exact (entire_orbit c X Y).apply_eq_apply_of_bounded hb (t : ℂ) 0
  have hd := adVelocity c X Y
  rw [ht] at hd
  exact hd.unique (hasDerivAt_const _ _)

open GermContinuation

omit [ConnectedSpace G] [FiniteDimensional ℂ E] in
/-- An adjoint field locally carried by actual horizontal transport is
fixed by the monodromy of every loop at its base point. -/
theorem adjoint_transport {S : Type*} [TopologicalSpace S]
    (c : ExpChart G E) {L : LieCharts G} (a : Connection L S)
    (s : S → E) (hs : ∀ x, ∀ᶠ y in 𝓝 x, c.Ad (a.val x y) (s x) = s y)
    {x y : S} (p : Path.Homotopic.Quotient x y) : c.Ad (transport a p) (s x) = s y := by
  apply rayUnique c
  intro t
  let k (w : S) := c.exp (t • s w)
  have hk (u : S) : ∀ᶠ v in 𝓝 u, k v * a.val u v = a.val u v * k u := by
    filter_upwards [hs u] with v hv
    have e := expAd c (a.val u v) (t • s u)
    rw [adScale,hv] at e
    exact (mul_inv_eq_iff_eq_mul.mp e.symm).symm
  rw [← adScale c,expAd c]
  exact mul_inv_eq_iff_eq_mul.mpr (carry_gauge a (b := a) k hk p)

/-- Vanishing for the adjoint local system of an irreducible flat connection. -/
theorem Gauge.parallel_zero (D : Gauge c K h) (ss : SemisimpleGroup G)
    (L : LieCharts G) (hl : CompatibleExponential c L)
    {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    (a : Connection L S) (s : S → E)
    (hs : ∀ x, ∀ᶠ y in 𝓝 x, c.Ad (a.val x y) (s x) = s y) :
    ∀ x, s x = 0 := by
  intro x
  let H : Subgroup G :=
    { carrier := {g | c.Ad g (s x) = s x}
      one_mem' := adOne c _
      mul_mem' := by
        intro g t hg ht
        change c.Ad g (s x) = s x at hg
        change c.Ad t (s x) = s x at ht
        change c.Ad (g*t) (s x) = s x
        rw [adMul,ht,hg]
      inv_mem' := by
        intro g hg
        change c.Ad g (s x) = s x at hg
        change c.Ad g⁻¹ (s x) = s x
        apply adInjective c g
        rw [← adMul,mul_inv_cancel,adOne,hg] }
  refine D.adjoint_fixed_zero ss L hl H.subtype ?_ (s x) (fun g => g.property)
  intro χ hχ hp hc
  let r (y : S) := transport a (route x y)
  have hr (y : S) : c.Ad (r y) (s x) = s y := adjoint_transport c a s hs _
  apply a.property.2.2 χ hχ hp
  refine ⟨r,fun y => ?_⟩
  filter_upwards [hs y] with z hz
  apply hc ⟨_,?_⟩
  change c.Ad ((r z)⁻¹ * a.val y z * r y) (s x) = s x
  rw [adMul,adMul,hr,hz,← hr z,← adMul,inv_mul_cancel,adOne]

end ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
end
