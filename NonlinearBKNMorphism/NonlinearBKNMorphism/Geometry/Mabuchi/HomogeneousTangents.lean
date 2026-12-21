import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! Li–Sheng, arXiv 2602.13838v3, proof of Proposition 5.27.
We use a centred holomorphic group chart. Its real model is the real Lie
algebra. The quotient has the usual smooth structure given by locally
smooth lifts. We use left trivializations of velocities of lifts. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit

set_option maxHeartbeats 2700000

structure LieChart (G : Type*) (E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  e : OpenPartialHomeomorph G E
  one_mem : (1 : G) ∈ e.source
  centre : e 1 = 0
  product : ContDiffAt ℂ ∞ (fun p : E × E => e (e.symm p.1 * e.symm p.2)) (0,0)
  inversion : ContDiffAt ℂ ∞ (fun x : E => e (e.symm x)⁻¹) 0
  conjugation : ∀ a : G, ContDiffAt ℂ ∞ (fun x : E => e (a * e.symm x * a⁻¹)) 0

namespace LieChart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable {P : LieChart G E} {K : Subgroup G}

lemma zero_mem (P : LieChart G E) : (0 : E) ∈ P.e.target := by
  rw [← P.centre]
  exact P.e.map_source P.one_mem

lemma symm_zero (P : LieChart G E) : P.e.symm 0 = 1 := by
  rw [← P.centre, P.e.left_inv P.one_mem]

structure Curve (P : LieChart G E) (c : ℝ → G) (X : E) : Prop where
  start : c 0 = 1
  cont : ContinuousAt c 0
  speed : HasDerivAt (fun t => P.e (c t)) X 0

/-- The group exponential, specified by its one-parameter subgroups
and their velocities in the centred chart. -/
structure Exponential (P : LieChart G E) where
  exp : E → G
  add_time : ∀ X : E, ∀ s t : ℝ, exp ((s+t) • X) = exp (s • X) * exp (t • X)
  tangent : ∀ X : E, P.Curve (fun t : ℝ => exp (t • X)) X

variable {c d : ℝ → G} {X Y : E}

lemma Curve.inverse_chart (hc : P.Curve c X) :
    ∀ᶠ t in 𝓝 (0 : ℝ), P.e.symm (P.e (c t)) = c t := by
  have hm : c 0 ∈ P.e.source := by rw [hc.start]; exact P.one_mem
  filter_upwards [hc.cont (P.e.open_source.mem_nhds hm)] with t ht
  exact P.e.left_inv ht

lemma Curve.chain (hc : P.Curve c X) (f : G → ℝ)
    (hf : DifferentiableAt ℝ (fun x => f (P.e.symm x)) 0) :
    HasDerivAt (fun t => f (c t)) (fderiv ℝ (fun x => f (P.e.symm x)) 0 X) 0 := by
  have h : HasFDerivAt (fun x => f (P.e.symm x))
      (fderiv ℝ (fun x => f (P.e.symm x)) 0) (P.e (c 0)) := by
    rw [hc.start,P.centre]
    exact hf.hasFDerivAt
  refine (h.comp_hasDerivAt 0 hc.speed).congr_of_eventuallyEq ?_
  filter_upwards [hc.inverse_chart] with t ht
  simp only [Function.comp_apply, ht]

lemma constant_curve (P : LieChart G E) : P.Curve (fun _ => 1) 0 :=
  ⟨rfl, continuousAt_const, hasDerivAt_const _ _⟩

lemma line_inverse (P : LieChart G E) (X : E) :
    (fun t : ℝ => P.e (P.e.symm (t • X))) =ᶠ[𝓝 0] (fun t => t • X) := by
  have h : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,zero_smul] using
      (show ContinuousAt (fun t : ℝ => t • X) 0 from continuousAt_id.smul continuousAt_const)
  filter_upwards [h (P.e.open_target.mem_nhds P.zero_mem)] with t ht
  exact P.e.right_inv ht

lemma line (P : LieChart G E) (X : E) : P.Curve (fun t : ℝ => P.e.symm (t • X)) X := by
  have h : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const X
  have hi : ContinuousAt P.e.symm ((0 : ℝ) • X) := by
    rw [zero_smul]
    exact P.e.symm.continuousAt P.zero_mem
  exact ⟨by rw [zero_smul,P.symm_zero],Filter.Tendsto.comp hi h.continuousAt,
    h.congr_of_eventuallyEq (P.line_inverse X)⟩

lemma pair_speed {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : ℝ → V} {v : ℝ → W}
    {x : V} {y : W} (hu : HasDerivAt u x 0) (hv : HasDerivAt v y 0) :
    HasDerivAt (fun t => (u t,v t)) (x,y) 0 := by
  have h : HasFDerivAt (fun t => (u t,v t))
      ((ContinuousLinearMap.toSpanSingleton ℝ x).prod
        (ContinuousLinearMap.toSpanSingleton ℝ y)) (0 : ℝ) := hu.prodMk hv
  have hd := h.hasDerivAt
  change HasDerivAt (fun t => (u t,v t)) ((1 : ℝ) • x,(1 : ℝ) • y) 0 at hd
  simpa only [one_smul] using hd

/-- Multiplication in the centred chart. -/
private def chartProduct (P : LieChart G E) (p : E × E) : E :=
  P.e (P.e.symm p.1 * P.e.symm p.2)

private lemma product_real (P : LieChart G E) :
    ContDiffAt ℝ ∞ P.chartProduct (0,0) := by
  have h : ContDiffAt ℂ ∞ P.chartProduct (0,0) := P.product
  first
  | exact h.restrict_scalars ℝ
  | exact h.restrictScalars ℝ
  | exact ContDiffWithinAt.restrict_scalars ℝ h
  | exact ContDiffWithinAt.restrictScalars ℝ h

/-- The left invariant vector field with identity value X, in coordinates. -/
private def leftField (P : LieChart G E) (X x : E) : E :=
  fderiv ℝ P.chartProduct (x,0) (0,X)

private lemma leftField_smooth (P : LieChart G E) (X : E) :
    ContDiffAt ℝ 1 (P.leftField X) 0 := by
  let i : E → E × E := fun x => (x,0)
  have hi : ContDiffAt ℝ ∞ i 0 := contDiffAt_id.prodMk contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ P.chartProduct) (i 0) :=
    P.product_real.fderiv_right (by simp)
  have hz : ContDiffAt ℝ ∞ (fun _ : E => ((0 : E),X)) 0 := contDiffAt_const
  exact ((hd.comp (0 : E) hi).clm_apply hz).of_le (by simp)

private lemma product_near (P : LieChart G E) :
    ∀ᶠ x in 𝓝 (0 : E), x ∈ P.e.target ∧ (P.e.symm x)⁻¹ ∈ P.e.source ∧
      DifferentiableAt ℝ P.chartProduct (x,0) ∧
      DifferentiableAt ℝ P.chartProduct (P.e ((P.e.symm x)⁻¹),x) := by
  have h₁ : ContDiffAt ℝ 1 P.chartProduct (0,0) := P.product_real.of_le (by simp)
  have hn : ∀ᶠ p in 𝓝 ((0 : E),(0 : E)), ContDiffAt ℝ 1 P.chartProduct p := by
    apply h₁.eventually <;> simp
  have hi : (P.e.symm 0)⁻¹ ∈ P.e.source := by
    rw [P.symm_zero,inv_one]
    exact P.one_mem
  have hc : ContinuousAt (fun x : E => (P.e.symm x)⁻¹) 0 :=
    (P.e.symm.continuousAt P.zero_mem).inv
  have ht : Tendsto (fun x : E => (x,(0 : E))) (𝓝 0) (𝓝 (0,0)) :=
    (show ContinuousAt (fun x : E => (x,(0 : E))) 0 from
      continuousAt_id.prodMk continuousAt_const)
  have hu : Tendsto (fun x : E => (P.e ((P.e.symm x)⁻¹),x)) (𝓝 0) (𝓝 (0,0)) := by
    have h : ContinuousAt (fun x : E => (P.e ((P.e.symm x)⁻¹),x)) 0 :=
      P.inversion.continuousAt.prodMk continuousAt_id
    simpa only [ContinuousAt,P.symm_zero,inv_one,P.centre] using h
  filter_upwards [P.e.open_target.mem_nhds P.zero_mem,
    hc (P.e.open_source.mem_nhds hi),ht.eventually hn,hu.eventually hn]
    with x hx hx' hd hd'
  exact ⟨hx,hx',hd.differentiableAt (by simp),hd'.differentiableAt (by simp)⟩

/-- Translating a solution of the coordinate ODE back to the identity
recovers its prescribed Lie algebra velocity. -/
private lemma leftField_velocity (P : LieChart G E) (X : E) {x : E}
    (hx : x ∈ P.e.target) (hi : (P.e.symm x)⁻¹ ∈ P.e.source)
    (hd : DifferentiableAt ℝ P.chartProduct (x,0))
    (he : DifferentiableAt ℝ P.chartProduct (P.e ((P.e.symm x)⁻¹),x))
    {β : ℝ → E} (h0 : β 0 = x) (hβ : HasDerivAt β (P.leftField X x) 0) :
    P.Curve (fun r => (P.e.symm x)⁻¹ * P.e.symm (β r)) X := by
  let a := P.e.symm x
  let u := P.e (a⁻¹)
  have ha : a ∈ P.e.source := P.e.symm.map_source hx
  have hu : P.e.symm u = a⁻¹ := P.e.left_inv hi
  have hline : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const X
  let b := fun r : ℝ => P.chartProduct (x,r • X)
  have hb0 : b 0 = x := by
    simp only [b,chartProduct,zero_smul,P.symm_zero,mul_one,P.e.right_inv hx]
  have hbd : HasDerivAt b (P.leftField X x) 0 := by
    let p : ℝ → E × E := fun r => (x,r • X)
    have hp : HasDerivAt p (0,X) 0 :=
      pair_speed (hasDerivAt_const (0 : ℝ) x) hline
    have h : HasFDerivAt P.chartProduct (fderiv ℝ P.chartProduct (x,0)) (p 0) := by
      simp only [p,zero_smul]
      exact hd.hasFDerivAt
    exact h.comp_hasDerivAt (0 : ℝ) hp
  let V := fderiv ℝ P.chartProduct (u,x) (0,P.leftField X x)
  have aux (γ : ℝ → E) (hγ : γ 0 = x) (hγ' : HasDerivAt γ (P.leftField X x) 0) :
      HasDerivAt (fun r => P.e (a⁻¹ * P.e.symm (γ r))) V 0 := by
    let p : ℝ → E × E := fun r => (u,γ r)
    have hp : HasDerivAt p (0,P.leftField X x) 0 :=
      pair_speed (hasDerivAt_const (0 : ℝ) u) hγ'
    have h : HasFDerivAt P.chartProduct (fderiv ℝ P.chartProduct (u,x)) (p 0) := by
      simp only [p,hγ]
      exact he.hasFDerivAt
    have hh : HasDerivAt (fun r => P.chartProduct (u,γ r)) V 0 :=
      h.comp_hasDerivAt (0 : ℝ) hp
    simpa only [chartProduct,hu] using hh
  have hV : V = X := by
    apply (aux b hb0 hbd).unique
    refine (P.line X).speed.congr_of_eventuallyEq ?_
    have hm : a * P.e.symm ((0 : ℝ) • X) ∈ P.e.source := by
      rw [zero_smul,P.symm_zero,mul_one]
      exact ha
    have hc : ContinuousAt (fun r : ℝ => a * P.e.symm (r • X)) 0 :=
      continuousAt_const.mul (P.line X).cont
    filter_upwards [hc (P.e.open_source.mem_nhds hm)] with r hr
    change P.e (a⁻¹ * P.e.symm (P.e (a * P.e.symm (r • X)))) = P.e (P.e.symm (r • X))
    rw [P.e.left_inv hr,inv_mul_cancel_left]
  have hcont : ContinuousAt P.e.symm (β 0) := by
    rw [h0]
    exact P.e.symm.continuousAt hx
  refine ⟨by rw [h0,inv_mul_cancel],
    continuousAt_const.mul (hcont.comp hβ.continuousAt),?_⟩
  rw [← hV]
  exact aux β h0 hβ

/-- Local integral curves of the left invariant field suffice to identify
Lie algebra stabilizers. Existence follows from the finite-dimensional
Picard–Lindelöf theorem in the centred group chart. -/
theorem exists_local_generator [FiniteDimensional ℝ E] (P : LieChart G E) (X : E) :
    ∃ c : ℝ → G, P.Curve c X ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), P.Curve (fun t => (c s)⁻¹ * c (s+t)) X := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r,hr,ε,hε,hsol⟩ :=
    (P.leftField_smooth X).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨α,h0,hd⟩ := hsol 0 (by rw [Metric.mem_closedBall,dist_self]; exact hr.le)
  have hm : (0 : ℝ) ∈ Ioo (0-ε) (0+ε) :=
    ⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩
  have ha : Tendsto α (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,h0] using (hd 0 hm).continuousAt
  let c := fun t => P.e.symm (α t)
  have hc0 : c 0 = 1 := by simp only [c,h0,P.symm_zero]
  have hh : ∀ᶠ s in 𝓝 (0 : ℝ), P.Curve (fun t => (c s)⁻¹ * c (s+t)) X := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2,ha.eventually P.product_near] with s hs hn
    have ht : HasDerivAt (fun t : ℝ => s+t) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add s
    have hv : HasDerivAt α (P.leftField X (α s)) (s+0) := by
      rw [add_zero]
      exact hd s hs
    have hw : HasDerivAt (fun t : ℝ => α (s+t)) (P.leftField X (α s)) 0 := by
      simpa only [Function.comp_def,one_smul] using HasDerivAt.scomp (0 : ℝ) hv ht
    exact P.leftField_velocity X (x := α s) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
      (β := fun t : ℝ => α (s+t)) (by rw [add_zero]) hw
  refine ⟨c,?_,hh⟩
  simpa only [hc0,inv_one,one_mul,zero_add] using hh.self_of_nhds

lemma Curve.mul (hc : P.Curve c X) (hd : P.Curve d Y) :
    P.Curve (fun t => c t * d t) (X + Y) := by
  let m := fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)
  let D := fderiv ℝ m (0,0)
  have hm : DifferentiableAt ℝ m (0,0) :=
    ((P.product.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).differentiableAt
  have aux {u v : ℝ → G} {x y : E} (hu : P.Curve u x) (hv : P.Curve v y) :
      HasDerivAt (fun t => P.e (u t * v t)) (D (x,y)) 0 := by
    let p := fun t : ℝ => (P.e (u t),P.e (v t))
    have hp : HasDerivAt p (x,y) 0 := pair_speed hu.speed hv.speed
    have h : HasFDerivAt m D (p 0) := by
      simp only [p,hu.start,hv.start,P.centre]
      exact hm.hasFDerivAt
    refine (h.comp_hasDerivAt 0 hp).congr_of_eventuallyEq ?_
    filter_upwards [hu.inverse_chart,hv.inverse_chart] with t ht ht'
    simp only [Function.comp_apply,m,p,ht,ht']
  have hx : D (X,0) = X := by
    have h := aux hc (constant_curve P)
    simp only [mul_one] at h
    exact h.unique hc.speed
  have hy : D (0,Y) = Y := by
    have h := aux (constant_curve P) hd
    simp only [one_mul] at h
    exact h.unique hd.speed
  have hxy : D (X,Y) = X + Y := by
    rw [show (X,Y) = (X,0) + (0,Y) by simp,map_add,hx,hy]
  refine ⟨by rw [hc.start,hd.start,mul_one],hc.cont.mul hd.cont,?_⟩
  rw [← hxy]
  exact aux hc hd

lemma Curve.scale (hc : P.Curve c X) (r : ℝ) :
    P.Curve (fun t => c (t*r)) (r • X) := by
  have ht : HasDerivAt (fun t : ℝ => t*r) r 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const r
  have h : HasDerivAt (fun t => P.e (c t)) X (0*r) := by rw [zero_mul]; exact hc.speed
  have hcont : ContinuousAt c (0*r) := by rw [zero_mul]; exact hc.cont
  refine ⟨by rw [zero_mul,hc.start],Filter.Tendsto.comp hcont ht.continuousAt,?_⟩
  change HasDerivAt ((fun s : ℝ => P.e (c s)) ∘ (fun t : ℝ => t * r)) (r • X) (0 : ℝ)
  exact HasDerivAt.scomp (0 : ℝ) h ht

def ad (P : LieChart G E) (a : G) : E →L[ℂ] E :=
  fderiv ℂ (fun x => P.e (a * P.e.symm x * a⁻¹)) 0

lemma Curve.conj (hc : P.Curve c X) (a : G) :
    P.Curve (fun t => a * c t * a⁻¹) (P.ad a X) := by
  have h : HasFDerivAt (fun x => P.e (a * P.e.symm x * a⁻¹))
      ((P.ad a).restrictScalars ℝ) (P.e (c 0)) := by
    rw [hc.start,P.centre]
    exact ((P.conjugation a).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  refine ⟨by rw [hc.start,mul_one,mul_inv_cancel],
    (continuousAt_const.mul hc.cont).mul continuousAt_const,?_⟩
  refine (h.comp_hasDerivAt 0 hc.speed).congr_of_eventuallyEq ?_
  filter_upwards [hc.inverse_chart] with t ht
  simp only [Function.comp_apply,ht]

lemma ad_one (P : LieChart G E) (X : E) : P.ad 1 X = X := by
  have h := ((P.line X).conj 1).speed
  simp only [one_mul,inv_one,mul_one] at h
  exact h.unique (P.line X).speed

lemma ad_mul (P : LieChart G E) (a b : G) (X : E) :
    P.ad (a*b) X = P.ad a (P.ad b X) := by
  have h := ((P.line X).conj (a*b)).speed
  have h' := (((P.line X).conj b).conj a).speed
  simp only [mul_inv_rev,mul_assoc] at h h'
  exact h.unique h'

/-- Tangents of curves in the subgroup at the identity. -/
def lie (P : LieChart G E) (K : Subgroup G) : Submodule ℝ E where
  carrier := {X | ∃ c : ℝ → G, P.Curve c X ∧ ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ K}
  zero_mem' := ⟨_,constant_curve P,Eventually.of_forall (fun _ => K.one_mem)⟩
  add_mem' := by
    rintro x y ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩
    refine ⟨_,hu.mul hv,?_⟩
    filter_upwards [hu',hv'] with t ht ht'
    exact K.mul_mem ht ht'
  smul_mem' := by
    rintro r x ⟨u,hu,hu'⟩
    have ht : Tendsto (fun t : ℝ => t*r) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,zero_mul] using
        (show ContinuousAt (fun t : ℝ => t*r) 0 from continuousAt_id.mul continuousAt_const)
    exact ⟨_,hu.scale r,ht.eventually hu'⟩

def conjugateLie (P : LieChart G E) {a : G} (ha : a ∈ K) (v : P.lie K) : P.lie K := by
  refine ⟨P.ad a v,?_⟩
  obtain ⟨c,hc,hk⟩ := v.property
  refine ⟨_,hc.conj a,?_⟩
  filter_upwards [hk] with t ht
  exact K.mul_mem (K.mul_mem ha ht) (K.inv_mem ha)

lemma ad_mem (P : LieChart G E) {a : G} (ha : a ∈ K) (X : E) :
    P.ad a X ∈ P.lie K ↔ X ∈ P.lie K := by
  constructor
  · intro h
    have h' := (P.conjugateLie (K.inv_mem ha) ⟨_,h⟩).property
    change P.ad a⁻¹ (P.ad a X) ∈ P.lie K at h'
    rw [← P.ad_mul,inv_mul_cancel,P.ad_one] at h'
    exact h'
  · intro h
    exact (P.conjugateLie ha ⟨X,h⟩).property

/-- Compact real form in the direct-sum characterization. -/
def RealForm (P : LieChart G E) (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ X : E, ∃! p : P.lie K × P.lie K,
    X = (p.1 : E) + Complex.I • (p.2 : E)

def split (R : P.RealForm K) (X : E) := Classical.choose (R.2 X).exists

lemma split_spec (R : P.RealForm K) (X : E) :
    X = ((split R X).1 : E) + Complex.I • ((split R X).2 : E) :=
  Classical.choose_spec (R.2 X).exists

lemma split_of (R : P.RealForm K) {X : E} (p : P.lie K × P.lie K)
    (h : X = (p.1 : E) + Complex.I • (p.2 : E)) : split R X = p :=
  (R.2 X).unique (split_spec R X) h

def imaginary (R : P.RealForm K) : E →ₗ[ℝ] P.lie K where
  toFun X := (split R X).2
  map_add' X Y := by
    have h : split R (X+Y) = split R X + split R Y := by
      apply split_of R
      change X + Y = ((split R X).1 : E) + ((split R Y).1 : E) +
        Complex.I • (((split R X).2 : E) + ((split R Y).2 : E))
      rw [smul_add]
      calc
        _ = (((split R X).1 : E) + Complex.I • ((split R X).2 : E)) +
            (((split R Y).1 : E) + Complex.I • ((split R Y).2 : E)) :=
          congrArg₂ (· + ·) (split_spec R X) (split_spec R Y)
        _ = _ := by abel
    exact congrArg Prod.snd h
  map_smul' r X := by
    have h : split R (r • X) = r • split R X := by
      apply split_of R
      change r • X = r • ((split R X).1 : E) + Complex.I • r • ((split R X).2 : E)
      have e := congrArg (fun x : E => r • x) (split_spec R X)
      rw [smul_add,smul_comm r Complex.I] at e
      exact e
    exact congrArg Prod.snd h

lemma imaginary_axis (R : P.RealForm K) (v : P.lie K) :
    imaginary R (Complex.I • (v : E)) = v := by
  exact congrArg Prod.snd (split_of R (X := Complex.I • (v : E)) (0,v) (by simp))

lemma imaginary_zero (R : P.RealForm K) (X : E) :
    imaginary R X = 0 ↔ X ∈ P.lie K := by
  constructor
  · intro h
    have e := split_spec R X
    change X = ((split R X).1 : E) + Complex.I • (imaginary R X : E) at e
    rw [h,Submodule.coe_zero,smul_zero,add_zero] at e
    rw [e]
    exact (split R X).1.property
  · intro h
    exact congrArg Prod.snd (split_of R (X := X) (⟨X,h⟩,0) (by simp))

lemma imaginary_ad (R : P.RealForm K) {a : G} (ha : a ∈ K) (X : E) :
    imaginary R (P.ad a X) = P.conjugateLie ha (imaginary R X) := by
  have h : split R (P.ad a X) =
      (P.conjugateLie ha (split R X).1,P.conjugateLie ha (split R X).2) := by
    apply split_of R
    change P.ad a X = P.ad a ((split R X).1 : E) +
      Complex.I • P.ad a ((split R X).2 : E)
    simpa only [map_add,map_smul] using congrArg (P.ad a) (split_spec R X)
  exact congrArg Prod.snd h

def axisMap (P : LieChart G E) (K : Subgroup G) : P.lie K →ₗ[ℝ] E where
  toFun v := Complex.I • (v : E)
  map_add' x y := smul_add _ (x : E) (y : E)
  map_smul' r x := smul_comm Complex.I r (x : E)

def project (K : Subgroup G) (a : G) : G ⧸ K := QuotientGroup.mk a

def rep (q : G ⧸ K) : G := Quotient.out q

lemma project_rep (q : G ⧸ K) : project K (rep q) = q := Quotient.out_eq q

lemma project_eq (K : Subgroup G) (a b : G) :
    project K a = project K b ↔ a⁻¹ * b ∈ K := QuotientGroup.eq

def left (b : G) (q : G ⧸ K) : G ⧸ K := project K (b * rep q)

lemma left_project (K : Subgroup G) (b a : G) :
    left b (project K a) = project K (b*a) := by
  apply (project_eq K _ _).mpr
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using
    (project_eq K _ _).mp (project_rep (project K a))

lemma left_inverse (b : G) (q : G ⧸ K) : left b⁻¹ (left b q) = q := by
  have h (a : G) : left b⁻¹ (left b (project K a)) = project K a := by
    rw [left_project,left_project,inv_mul_cancel_left]
  simpa only [project_rep] using h (rep q)

/-- Coordinates on the quotient tangent use the imaginary summand at a
chosen representative. Changing a lift conjugates its left velocity. -/
def dProject (R : P.RealForm K) (a : G) : E →ₗ[ℝ] P.lie K :=
  (imaginary R).comp ((P.ad ((rep (project K a))⁻¹ * a)).restrictScalars ℝ).toLinearMap

lemma dProject_apply (R : P.RealForm K) (a : G) (X : E) :
    dProject R a X = imaginary R (P.ad ((rep (project K a))⁻¹ * a) X) := rfl

lemma dProject_zero (R : P.RealForm K) (a : G) (X : E) :
    dProject R a X = 0 ↔ X ∈ P.lie K := by
  rw [dProject_apply,imaginary_zero]
  exact P.ad_mem ((project_eq K _ _).mp (project_rep (project K a))) X

lemma dProject_surjective (R : P.RealForm K) (a : G) :
    Function.Surjective (dProject R a) := by
  intro v
  let g := (rep (project K a))⁻¹ * a
  refine ⟨P.ad g⁻¹ (Complex.I • (v : E)),?_⟩
  change imaginary R (P.ad g (P.ad g⁻¹ (Complex.I • (v : E)))) = v
  rw [← P.ad_mul,mul_inv_cancel,P.ad_one,imaginary_axis]

lemma dProject_shift (R : P.RealForm K) {a b : G}
    (h : project K a = project K b) (X : E) :
    dProject R a (P.ad (a⁻¹*b) X) = dProject R b X := by
  rw [dProject_apply,dProject_apply,h,← P.ad_mul]
  rw [show (rep (project K b))⁻¹ * a * (a⁻¹*b) = (rep (project K b))⁻¹ * b by group]

lemma dProject_axis (R : P.RealForm K) (a : G) (X : E) :
    dProject R a (Complex.I • (imaginary R X : E)) = dProject R a X := by
  have h := (project_eq K _ _).mp (project_rep (project K a))
  rw [dProject_apply,dProject_apply,imaginary_ad R h,imaginary_ad R h,imaginary_axis]

def dLeft (R : P.RealForm K) (b : G) (q : G ⧸ K) : P.lie K →ₗ[ℝ] P.lie K :=
  (dProject R (b * rep q)).comp (P.axisMap K)

theorem dLeft_project (R : P.RealForm K) (b a : G) (X : E) :
    dLeft R b (project K a) (dProject R a X) = dProject R (b*a) X := by
  let r := rep (project K a)
  have hr : project K r = project K a := project_rep _
  have he : project K (b*r) = project K (b*a) := by
    rw [← left_project,← left_project,hr]
  change dProject R (b*r) (Complex.I • (dProject R a X : E)) = _
  rw [dProject_apply R a,dProject_axis]
  change dProject R (b*r) (P.ad (r⁻¹*a) X) = _
  rw [show r⁻¹*a = (b*r)⁻¹*(b*a) by group]
  exact dProject_shift R he X

/-- A velocity is represented by a germ of a differentiable lift.
The scalar test-function characterization is proved in the orbit file. -/
def QuotientVelocity (R : P.RealForm K) (p : ℝ → G ⧸ K) (v : P.lie K) : Prop :=
  ∃ (a : G) (c : ℝ → G) (X : E), P.Curve (fun t => a⁻¹ * c t) X ∧
    p =ᶠ[𝓝 0] (fun t => project K (c t)) ∧ dProject R a X = v

lemma lifted_start {a : G} {p : ℝ → G ⧸ K}
    (hc : P.Curve (fun t => a⁻¹ * c t) X)
    (he : p =ᶠ[𝓝 0] (fun t => project K (c t))) : p 0 = project K a := by
  have h0 : a⁻¹ * c 0 = 1 := hc.start
  have h : c 0 = a := by
    calc
      _ = a * (a⁻¹ * c 0) := by group
      _ = a := by rw [h0,mul_one]
  exact he.self_of_nhds.trans (congrArg (project K) h)

lemma recenter {R : P.RealForm K} {p : ℝ → G ⧸ K} {v : P.lie K}
    (hp : QuotientVelocity R p v) (r : G) (hr : project K r = p 0) :
    ∃ (c : ℝ → G) (X : E), P.Curve c X ∧
      p =ᶠ[𝓝 0] (fun t => project K (r * c t)) ∧ dProject R r X = v := by
  obtain ⟨a,c,X,hc,he,rfl⟩ := hp
  have h := hr.trans (lifted_start hc he)
  let g := r⁻¹*a
  have hg : g ∈ K := (project_eq K r a).mp h
  refine ⟨_,_,hc.conj g,?_,dProject_shift R h X⟩
  filter_upwards [he] with t ht
  rw [ht]
  apply (project_eq K _ _).mpr
  change (c t)⁻¹ * (r * (g * (a⁻¹ * c t) * g⁻¹)) ∈ K
  rw [show (c t)⁻¹ * (r * (g * (a⁻¹ * c t) * g⁻¹)) = g⁻¹ by dsimp only [g]; group]
  exact K.inv_mem hg

lemma velocity_left {R : P.RealForm K} {p : ℝ → G ⧸ K} {v : P.lie K}
    (hp : QuotientVelocity R p v) (b : G) :
    QuotientVelocity R (fun t => left b (p t)) (dLeft R b (p 0) v) := by
  obtain ⟨a,c,X,hc,he,rfl⟩ := hp
  refine ⟨b*a,fun t => b*c t,X,?_,?_,?_⟩
  · simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hc
  · filter_upwards [he] with t ht
    rw [ht,left_project]
  · rw [lifted_start hc he,dLeft_project]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def SmoothLiftAt (P : LieChart G E) (s : D → G) (x : D) : Prop :=
  ContinuousAt s x ∧ ContDiffAt ℝ ∞ (fun y => P.e ((s x)⁻¹ * s y)) x

def PlotAt (P : LieChart G E) (p : D → G ⧸ K) (x : D) : Prop :=
  ∃ s : D → G, P.SmoothLiftAt s x ∧ p =ᶠ[𝓝 x] (fun y => project K (s y))

lemma plot_left {p : D → G ⧸ K} {x : D} (hp : P.PlotAt p x) (b : G) :
    P.PlotAt (fun y => left b (p y)) x := by
  obtain ⟨s,hs,he⟩ := hp
  refine ⟨fun y => b*s y,⟨continuousAt_const.mul hs.1,?_⟩,?_⟩
  · simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hs.2
  · filter_upwards [he] with y hy
    rw [hy,left_project]

lemma plot_velocity (R : P.RealForm K) {p : ℝ → G ⧸ K} (hp : P.PlotAt p 0) :
    ∃ v, QuotientVelocity R p v := by
  obtain ⟨s,hs,he⟩ := hp
  let X := deriv (fun t => P.e ((s 0)⁻¹ * s t)) 0
  exact ⟨dProject R (s 0) X,s 0,s,X,
    ⟨inv_mul_cancel _,continuousAt_const.mul hs.1,
      (hs.2.differentiableAt (by simp)).hasDerivAt⟩,he,rfl⟩

lemma realize_velocity (R : P.RealForm K) (q : G ⧸ K) (v : P.lie K) :
    ∃ p : ℝ → G ⧸ K, p 0 = q ∧ P.PlotAt p 0 ∧ QuotientVelocity R p v := by
  obtain ⟨X,hX⟩ := dProject_surjective R (rep q) v
  let c : ℝ → G := fun t => P.e.symm (t • X)
  have hc : P.Curve c X := P.line X
  let s : ℝ → G := fun t => rep q * c t
  have h0 : s 0 = rep q := by simp only [s,hc.start,mul_one]
  have he : (fun t => (rep q)⁻¹ * s t) = c := by
    funext t
    exact inv_mul_cancel_left _ _
  refine ⟨fun t => project K (s t),(congrArg (project K) h0).trans (project_rep q),?_,?_⟩
  · refine ⟨s,⟨continuousAt_const.mul hc.cont,?_⟩,EventuallyEq.rfl⟩
    rw [h0]
    have hh : ContDiffAt ℝ ∞ (fun t : ℝ => t • X) 0 := by fun_prop
    have h' : ContDiffAt ℝ ∞ (fun t => P.e (c t)) 0 :=
      hh.congr_of_eventuallyEq (P.line_inverse X)
    simpa only [s,inv_mul_cancel_left] using h'
  · refine ⟨rep q,s,X,?_,EventuallyEq.rfl,hX⟩
    rw [he]
    exact hc

def SmoothTest (P : LieChart G E) (K : Subgroup G) (f : G ⧸ K → ℝ) : Prop :=
  ∀ a : G, ContDiffAt ℝ ∞ (fun x => f (project K (a * P.e.symm x))) 0

/-- The smooth tensor criterion on the quotient, tested in left frames
on arbitrary smooth local lifts of finite-dimensional plots. -/
def SmoothTensor (R : P.RealForm K)
    (m : G ⧸ K → P.lie K →ₗ[ℝ] P.lie K →ₗ[ℝ] ℝ) : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℝ) (s : (Fin d → ℝ) → G) (U V : (Fin d → ℝ) → E),
    P.SmoothLiftAt s x → ContDiffAt ℝ ∞ U x → ContDiffAt ℝ ∞ V x →
    ContDiffAt ℝ ∞ (fun y => m (project K (s y))
      (dProject R (s y) (U y)) (dProject R (s y) (V y))) x

end LieChart
end ComplexFiberBundle.Geometry.Mabuchi.Orbit
end
