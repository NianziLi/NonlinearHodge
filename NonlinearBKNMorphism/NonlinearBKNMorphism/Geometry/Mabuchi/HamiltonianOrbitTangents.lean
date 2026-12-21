import NonlinearBKNMorphism.Geometry.Mabuchi.PullbackVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Li–Sheng, proof of Proposition 5.27. With inverse pullback, the
Hamiltonian equation for the positive infinitesimal action gives the
potential -2 times the normalized Hamiltonian of the imaginary part.
We also check the quotient tangent coordinates against scalar jets. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open LieChart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable {P : LieChart G E} {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]
variable {ω η : Forms n Y}

namespace HolAction

variable (A : HolAction P n Y)

def SmoothDescent (h : H0 η ω) : Prop :=
  ∀ (d : ℕ) (p : (Fin d → ℝ) → G ⧸ A.stabilizer ω) (x : Fin d → ℝ),
    P.PlotAt p x → ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ u v,
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : (Fin d → ℝ) × Coord n => (A.j h (p w.1)).val c w.2 u v) (x,z)

lemma smooth_descent (h : H0 η ω) : A.SmoothDescent h := by
  intro d p x hp c z hz u v
  obtain ⟨s,hs,he⟩ := hp
  let T := fun w : (Fin d → ℝ) × Coord n => (P.e ((s x)⁻¹ * s w.1),w.2)
  have ht : ContDiffAt ℝ (↑(⊤ : ℕ∞)) T (x,z) := (hs.2.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd
  have ht0 : T (x,z) = (0,z) := by simp only [T,inv_mul_cancel,P.centre]
  let c' := move (A.back (s x)) c
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : E × Coord n =>
      A.orbit ω (P.e.symm w.1) c' w.2 u v) (T (x,z)) := by
    rw [ht0]
    exact A.coefficient_smooth h.2.1 c' z hz u v
  refine (hf.comp _ ht).congr_of_eventuallyEq ?_
  have hn : ∀ᶠ y in 𝓝 x, (s x)⁻¹ * s y ∈ P.e.source := by
    have hc : ContinuousAt (fun y => (s x)⁻¹*s y) x := continuousAt_const.mul hs.1
    have hm : (s x)⁻¹ * s x ∈ P.e.source := by
      rw [inv_mul_cancel]
      exact P.one_mem
    exact hc (P.e.open_source.mem_nhds hm)
  have hfst : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
  filter_upwards [hfst.eventually he,hfst.eventually hn] with w hw hw'
  change (A.j h (p w.1)).val c w.2 u v =
    A.orbit ω (P.e.symm (P.e ((s x)⁻¹*s w.1))) c' w.2 u v
  rw [hw,A.j_project,P.e.left_inv hw']
  have heq : A.orbit ω (s w.1) = pull (A.back (s x)) (A.orbit ω ((s x)⁻¹*s w.1)) := by
    rw [← A.orbit_mul,mul_inv_cancel_left]
  rw [heq]
  rfl

lemma test_component (h : H0 η ω) (c : Patch n Y) (z u v : Coord n) :
    P.SmoothTest (A.stabilizer ω) (fun q => (A.j h q).val c z u v) := by
  intro a
  simp only [A.j_project,A.orbit_mul]
  exact A.coefficient_at h.2.1 (move (A.back a) c) z u v

/-- The lift construction gives precisely the first jets distinguished
by smooth scalar functions on the actual coset space. -/
theorem velocity_iff_tests [FiniteDimensional ℝ E] (h : H0 η ω)
    (R : P.RealForm (A.stabilizer ω)) {p q : ℝ → G ⧸ A.stabilizer ω}
    {v w : P.lie (A.stabilizer ω)} (hp : QuotientVelocity R p v)
    (hq : QuotientVelocity R q w) (h0 : p 0 = q 0) :
    v = w ↔ ∀ f : G ⧸ A.stabilizer ω → ℝ, P.SmoothTest (A.stabilizer ω) f →
      deriv (fun t => f (p t)) 0 = deriv (fun t => f (q t)) 0 := by
  let r := rep (p 0)
  have hr : project (A.stabilizer ω) r = p 0 := project_rep _
  obtain ⟨c,X,hc,hpc,hX⟩ := recenter hp r hr
  obtain ⟨d,Z,hd,hqd,hZ⟩ := recenter hq r (hr.trans h0)
  have he : v = w ↔ X-Z ∈ P.lie (A.stabilizer ω) := by
    rw [← hX,← hZ,← sub_eq_zero,← map_sub,dProject_zero]
  rw [he]
  constructor
  · intro hv f hf
    let F := fun a : G => f (project (A.stabilizer ω) (r*a))
    let D := fderiv ℝ (fun x => F (P.e.symm x)) 0
    have hF : DifferentiableAt ℝ (fun x => F (P.e.symm x)) 0 :=
      (hf r).differentiableAt (by simp)
    have hp' : HasDerivAt (fun t => f (p t)) (D X) 0 := by
      refine (hc.chain F hF).congr_of_eventuallyEq ?_
      filter_upwards [hpc] with t ht
      exact congrArg f ht
    have hq' : HasDerivAt (fun t => f (q t)) (D Z) 0 := by
      refine (hd.chain F hF).congr_of_eventuallyEq ?_
      filter_upwards [hqd] with t ht
      exact congrArg f ht
    rw [hp'.deriv,hq'.deriv]
    apply sub_eq_zero.mp
    rw [← map_sub]
    obtain ⟨u,hu,hk⟩ := hv
    apply (hu.chain F hF).unique
    refine (hasDerivAt_const (0 : ℝ) (f (project (A.stabilizer ω) r))).congr_of_eventuallyEq ?_
    filter_upwards [hk] with t ht
    apply congrArg f
    apply (project_eq _ _ _).mpr
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] using
      (A.stabilizer ω).inv_mem ht
  · intro hv
    rw [← A.kernel h.2.1,LinearMap.mem_ker,map_sub,sub_eq_zero]
    funext k z u b
    let k' := move (A.back r⁻¹) k
    let f := fun q => (A.j h q).val k' z u b
    have aux {a : ℝ → G} {U : E} {s : ℝ → G ⧸ A.stabilizer ω}
        (ha : P.Curve a U) (hs : s =ᶠ[𝓝 0] (fun t => project (A.stabilizer ω) (r*a t))) :
        HasDerivAt (fun t => f (s t)) (A.dF ω U k z u b) 0 := by
      refine (A.orbit_derivative h.2.1 ha k z u b).congr_of_eventuallyEq ?_
      filter_upwards [hs] with t ht
      unfold f
      rw [ht,A.j_project]
      change pull (A.back r⁻¹) (A.orbit ω (r*a t)) k z u b = _
      rw [← A.orbit_mul,inv_mul_cancel_left]
    have hh := hv f (A.test_component h k' z u b)
    rw [(aux hc hpc).deriv,(aux hd hqd).deriv] at hh
    exact hh

end HolAction

/-- The Hamiltonian hypothesis is specified by a smooth equivariant
moment map. The generator stored by HolAction is for the inverse map,
which accounts for the minus sign in the first-order equation. -/
structure MomentMap (A : HolAction P n Y) (ω : Forms n Y) where
  H : P.lie (A.stabilizer ω) →ₗ[ℝ] (Y → ℝ)
  smooth : ∀ ξ, SmoothPotential (n := n) (H ξ)
  hamiltonian : ∀ ξ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ v,
    fderiv ℝ (H ξ ∘ c.param) z v = -ω c z (A.field c (ξ : E) z) v
  equivariant : ∀ (a : G) (ha : a ∈ A.stabilizer ω) ξ,
    H (P.conjugateLie ha ξ) = H ξ ∘ (A.back a).e

lemma integrable_continuous {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → ℝ}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def meanValue (ω : Forms n Y) (f : Y → ℝ) : ℝ :=
  (∫ y, f y ∂volumeOf ω) / (volumeOf ω).real univ

namespace MomentMap

variable {A : HolAction P n Y} (M : MomentMap A ω)
    (R : P.RealForm (A.stabilizer ω))

def potential (X : E) (y : Y) : ℝ :=
  -2 * (M.H (imaginary R X) y - meanValue ω (M.H (imaginary R X)))

lemma potential_smooth (X : E) : SmoothPotential (n := n) (M.potential R X) := by
  have h := M.smooth (imaginary R X)
  exact ⟨continuous_const.mul (h.1.sub continuous_const),
    fun c => contDiffOn_const.mul ((h.2 c).sub contDiffOn_const)⟩

def tangent (h : Kahler ω) : E →ₗ[ℝ] (Y → ℝ) where
  toFun := M.potential R
  map_add' := by
    intro X Z
    letI := volume_finite h
    have hx := integrable_continuous (μ := volumeOf ω) (M.smooth (imaginary R X)).1
    have hz := integrable_continuous (μ := volumeOf ω) (M.smooth (imaginary R Z)).1
    funext y
    simp only [potential,meanValue,map_add,Pi.add_apply]
    rw [integral_add hx hz]
    ring
  map_smul' := by
    intro r X
    funext y
    simp only [potential,meanValue,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [integral_const_mul]
    ring

lemma tangent_smooth (h : Kahler ω) (X : E) :
    SmoothPotential (n := n) (M.tangent R h X) := M.potential_smooth R X

lemma tangent_zero (h : Kahler ω) {X : E} (hx : X ∈ P.lie (A.stabilizer ω)) :
    M.tangent R h X = 0 := by
  change M.potential R X = 0
  funext y
  simp [potential,meanValue,(imaginary_zero R X).mpr hx]

lemma tangent_normalized (h : Kahler ω) (X : E) :
    (∫ y, M.tangent R h X y ∂volumeOf ω) = 0 := by
  letI := volume_finite h
  let f := M.H (imaginary R X)
  have hi : Integrable f (volumeOf ω) := integrable_continuous (M.smooth _).1
  by_cases hn : (Set.univ : Set Y).Nonempty
  case neg =>
    have he : M.tangent R h X = 0 := by
      funext y
      exact (hn ⟨y,Set.mem_univ y⟩).elim
    simp [he]
  have hp : 0 < (volumeOf ω).real univ :=
    ENNReal.toReal_pos (ne_of_gt (volume_positive h isOpen_univ hn))
      (measure_ne_top _ _)
  have hm : (volumeOf ω).real univ * meanValue ω f = ∫ y, f y ∂volumeOf ω := by
    unfold meanValue
    field_simp [hp.ne']
  change (∫ y, -2 * (f y - meanValue ω f) ∂volumeOf ω) = 0
  rw [integral_const_mul,integral_sub hi (integrable_const _),integral_const,
    smul_eq_mul,hm,sub_self,mul_zero]

lemma potential_ad {a : G} (ha : a ∈ A.stabilizer ω) (X : E) :
    M.potential R (P.ad a X) = M.potential R X ∘ (A.back a).e := by
  have ht := integral_move (A.back a) ω (M.smooth (imaginary R X)).1
  have he : pull (A.back a) ω = ω := ha
  rw [he] at ht
  funext y
  simp only [potential,meanValue,imaginary_ad R ha,M.equivariant a ha,
    Function.comp_apply,ht]

lemma potential_axis (X : E) : M.potential R (Complex.I • (imaginary R X : E)) =
    M.potential R X := by
  funext y
  simp only [potential,imaginary_axis]

lemma contraction (X : E) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (h : Kahler ω) (v : Coord n) :
    ω c z (A.field c (Complex.I • (imaginary R X : E)) z) v =
    -fderiv ℝ (M.potential R X ∘ c.param) z (Complex.I • v) / 2 := by
  let ξ := imaginary R X
  have hf := (((M.smooth ξ).2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
    (by simp)
  have hp : HasFDerivAt (M.potential R X ∘ c.param)
      ((-2 : ℝ) • fderiv ℝ (M.H ξ ∘ c.param) z) z :=
    (hf.hasFDerivAt.sub_const (meanValue ω (M.H ξ))).const_smul (-2 : ℝ)
  have hj := (local_facts h c z hz).2.1 (A.field c (ξ : E) z) (Complex.I • v)
  rw [← mul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at hj
  rw [A.field_I c _ z hz,hp.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,
    M.hamiltonian ξ c z hz]
  change ω c z (Complex.I • A.field c (ξ : E) z) v = _
  linarith only [hj]

lemma dF_ddc (h : Kahler ω) (X : E) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) (u v : Coord n) :
    A.dF ω X c z u v = ddc (M.tangent R h X) c z u v := by
  have hk : A.dF ω ((split R X).1 : E) = 0 :=
    A.dF_lie h (split R X).1.property
  have he : A.dF ω X = A.dF ω (Complex.I • (imaginary R X : E)) := by
    have e := congrArg (A.dF ω) (split_spec R X)
    rw [map_add,hk,zero_add] at e
    exact e
  rw [he]
  exact A.dF_contraction h _ (M.potential R X) (M.potential_smooth R X)
    (fun d y hy b => M.contraction R X d y hy h b) c z hz u v

lemma orbit_velocity (h : Kahler ω) {c : ℝ → G} {X : E}
    (hc : P.Curve c X) :
    Velocity (fun t => A.orbit ω (c t)) (ddc (M.tangent R h X)) := by
  intro d z hz u v
  rw [← M.dF_ddc R h X d z hz u v]
  exact A.orbit_derivative h hc d z u v

def composePotential (f : Y → Y) : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun u := u ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential in normalized tangent-potential coordinates. -/
def dj (h : Kahler ω) (q : G ⧸ A.stabilizer ω) :
    P.lie (A.stabilizer ω) →ₗ[ℝ] (Y → ℝ) :=
  (composePotential (A.back (rep q)).e).comp
    ((M.tangent R h).comp (P.axisMap (A.stabilizer ω)))

lemma dj_project (h : Kahler ω) (a : G) (X : E) :
    M.dj R h (project (A.stabilizer ω) a) (dProject R a X) =
      M.tangent R h X ∘ (A.back a).e := by
  let r := rep (project (A.stabilizer ω) a)
  let g := r⁻¹*a
  have hg : g ∈ A.stabilizer ω := (project_eq _ _ _).mp (project_rep _)
  change M.potential R (Complex.I • (imaginary R (P.ad g X) : E)) ∘ (A.back r).e =
    M.potential R X ∘ (A.back a).e
  rw [M.potential_axis,M.potential_ad R hg]
  funext y
  simp only [Function.comp_apply,← A.mul]
  rw [show r*g = a by dsimp only [g]; group]

lemma dj_smooth (h : Kahler ω) (q : G ⧸ A.stabilizer ω)
    (v : P.lie (A.stabilizer ω)) : SmoothPotential (n := n) (M.dj R h q v) := by
  have hs := M.tangent_smooth R h (P.axisMap (A.stabilizer ω) v)
  exact ⟨hs.1.comp (A.back (rep q)).e.continuous,
    fun c => hs.2 (move (A.back (rep q)) c)⟩

lemma dj_normalized (h : H0 η ω) (q : G ⧸ A.stabilizer ω)
    (v : P.lie (A.stabilizer ω)) :
    (∫ y, M.dj R h.2.1 q v y ∂volumeOf (A.j h q).val) = 0 := by
  let X := P.axisMap (A.stabilizer ω) v
  exact (integral_move (A.back (rep q)) ω (M.tangent_smooth R h.2.1 X).1).trans
    (M.tangent_normalized R h.2.1 X)

/-- Differentiating j along an arbitrary quotient velocity, with the
holomorphic pullback calculation supplied by NormalizedMabuchiPullback. -/
theorem quotient_differential (h : H0 η ω)
    {p : ℝ → G ⧸ A.stabilizer ω} {v : P.lie (A.stabilizer ω)}
    (hp : QuotientVelocity R p v) :
    Velocity (fun t => (A.j h (p t)).val) (ddc (M.dj R h.2.1 (p 0) v)) := by
  obtain ⟨a,c,X,hc,he,rfl⟩ := hp
  rw [lifted_start hc he,M.dj_project]
  have hv := M.orbit_velocity R h.2.1 hc
  have ht := pull_potential_velocity (A.back a) _ _ hv
  intro d z hz u w
  refine (ht d z hz u w).congr_of_eventuallyEq ?_
  filter_upwards [he] with t hte
  rw [hte,A.j_project]
  change A.orbit ω (c t) d z u w = pull (A.back a) (A.orbit ω (a⁻¹*c t)) d z u w
  rw [← A.orbit_mul,mul_inv_cancel_left]

end MomentMap
end ComplexFiberBundle.Geometry.Mabuchi.Orbit
end
