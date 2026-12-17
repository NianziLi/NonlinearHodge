import ComplexFiberBundle.Geometry.GaugeTheory.HitchinRadialTransport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv 2602.13838v3, Joint moduli spaces of stable Higgs
bundles, proof of Proposition 6.25, line 2761. This is the auxiliary
infinitesimal gauge criterion used in passing from isomonodromy to a
zero flat deformation class.

We use matrix coordinates for the structure group, allowing any subgroup
of the units of a finite-dimensional real normed algebra. Complex matrices
are included by restriction of scalars. A flat principal bundle is presented
by parallel trivializations and locally constant transitions. Pointwise
reference frames specify, in particular, the marked frames.

In a parallel chart the covariant differential is the ordinary differential.
The perturbed transport is the solution of the transport ODE with coefficient
-s a(c'). Its derivative is computed using the analytic Volterra solution
from PaperGeometry. Paths are finite concatenations of parametrized C¹ arcs.
-/

namespace NzLean.VariationNonabelianHodgeStructure.HolonomyDetectsGaugeExactness

noncomputable section

open Filter Set MeasureTheory
open NonlinearHodge.PaperGeometry.RelativeHolonomy
open scoped Topology ContDiff Interval

set_option maxHeartbeats 2700000

universe uA uM uE uI

variable {A : Type uA} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {G : Subgroup Aˣ}

/-- The matrix of a group element in the chosen realization. -/
def rho (g : G) : A := ((g : Aˣ) : A)

private lemma rho_one : rho (1 : G) = (1 : A) := rfl

private lemma rho_mul (g h : G) : rho (g * h) = rho g * rho h := rfl

private lemma rho_inv_mul (g : G) : rho (g⁻¹) * rho g = 1 := by
  rw [← rho_mul, inv_mul_cancel, rho_one]

private lemma rho_mul_inv (g : G) : rho g * rho (g⁻¹) = 1 := by
  rw [← rho_mul, mul_inv_cancel, rho_one]

/-- The tangent space at the identity, defined by group curves. -/
def lieSpace (G : Subgroup Aˣ) : Submodule ℝ A where
  carrier := {v | ∃ c : ℝ → G, c 0 = 1 ∧
    HasDerivAt (fun s => rho (c s)) v (0 : ℝ)}
  zero_mem' := ⟨fun _ => 1, rfl, hasDerivAt_const (0 : ℝ) (rho (1 : G))⟩
  add_mem' := by
    rintro v w ⟨p, hp, dp⟩ ⟨q, hq, dq⟩
    refine ⟨fun t => p t * q t, by simp [hp, hq], ?_⟩
    have d := dp.mul dq
    simp only [hp, hq, rho_one, mul_one, one_mul] at d
    exact d
  smul_mem' := by
    rintro r v ⟨p, hp, dp⟩
    refine ⟨fun t => p (r * t), by simp [hp], ?_⟩
    have dr : HasDerivAt (fun t : ℝ => r * t) r (0 : ℝ) := by
      have d := (hasDerivAt_const (0 : ℝ) r).mul (hasDerivAt_id' (0 : ℝ))
      simp only [zero_mul, zero_add, mul_one] at d
      exact d
    have d : HasDerivAt (fun t => rho (p t)) v (r * 0) := by
      rw [mul_zero]
      exact dp
    exact d.scomp (0 : ℝ) dr

/-- Adjoint action in the reference frames. -/
def adj (g : G) (v : A) : A := rho g * v * rho (g⁻¹)

private lemma adj_one (v : A) : adj (1 : G) v = v := by
  simp only [adj, inv_one, rho_one, one_mul, mul_one]

private lemma adj_mul (g h : G) (v : A) : adj (g * h) v = adj g (adj h v) := by
  simp only [adj, mul_inv_rev, rho_mul, mul_assoc]

private lemma adj_undo (g : G) (v : A) : adj g (adj (g⁻¹) v) = v := by
  rw [← adj_mul, mul_inv_cancel, adj_one]

private lemma adj_injective (g : G) : Function.Injective (adj g) := by
  intro v w h
  have d := congrArg (adj (g⁻¹)) h
  simpa only [← adj_mul, inv_mul_cancel, adj_one] using d

private lemma adj_mem (g : G) {v : A} (hv : v ∈ lieSpace G) :
    adj g v ∈ lieSpace G := by
  change ∃ p : ℝ → G, p 0 = 1 ∧ HasDerivAt (fun t => rho (p t)) v (0 : ℝ) at hv
  obtain ⟨p, hp, dp⟩ := hv
  change ∃ p : ℝ → G, p 0 = 1 ∧
    HasDerivAt (fun t => rho (p t)) (adj g v) (0 : ℝ)
  refine ⟨fun t => g * p t * g⁻¹, by simp [hp], ?_⟩
  have d := ((hasDerivAt_const (0 : ℝ) (rho g)).mul dp).mul
    (hasDerivAt_const (0 : ℝ) (rho (g⁻¹)))
  simp only [zero_mul, mul_zero, zero_add, add_zero] at d
  exact d

private lemma adj_times (g : G) (v : A) : adj g v * rho g = rho g * v := by
  rw [adj, mul_assoc (rho g * v), rho_inv_mul, mul_one]

private lemma affine_times (g h : G) (v k : A) :
    adj g (adj (h⁻¹) v + k) * rho (g * h⁻¹) =
      rho (g * h⁻¹) * v + rho g * k * rho (h⁻¹) := by
  calc
    _ = adj g (adj (h⁻¹) v + k) * rho g * rho (h⁻¹) := by
      rw [rho_mul, mul_assoc]
    _ = rho g * ((adj (h⁻¹) v + k) * rho (h⁻¹)) := by
      rw [adj_times, mul_assoc]
    _ = _ := by
      rw [add_mul, adj_times, mul_add, rho_mul]
      simp only [mul_assoc]

/-- A parallel atlas for a flat principal bundle. The chart domains are
parametrized by the whole real coordinate space. The frame matrices
compare the parallel frames with pointwise reference frames. -/
structure FlatBundle (M : Type uM) (E : Type uE) (I : Type uI)
    [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Subgroup Aˣ) where
  chart : I → OpenPartialHomeomorph M E
  full : ∀ i, (chart i).target = Set.univ
  cover : ∀ x : M, ∃ i, x ∈ (chart i).source
  smooth_change : ∀ i j (z : E), (chart i).symm z ∈ (chart j).source →
    ContDiffAt ℝ ∞ (fun t => chart j ((chart i).symm t)) z
  frame : I → M → G
  parallel_change : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    ∀ᶠ y in 𝓝 x, (frame i y)⁻¹ * frame j y = (frame i x)⁻¹ * frame j x

variable {M : Type uM} {E : Type uE} {I : Type uI}
  [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : FlatBundle M E I G} {x y : M}

def FlatBundle.point (D : FlatBundle M E I G) (i : I) (z : E) : M :=
  (D.chart i).symm z

def FlatBundle.change (D : FlatBundle M E I G) (i j : I) (z : E) : E :=
  D.chart j (D.point i z)

/-- Local representatives of a smooth adjoint-valued one-form, including
both the pullback and adjoint transformations on overlaps. -/
structure OneForm (D : FlatBundle M E I G) where
  coeff : I → C(E, E →L[ℝ] A)
  smooth : ∀ i, ContDiff ℝ ∞ (coeff i)
  valued : ∀ i z v, coeff i z v ∈ lieSpace G
  overlap : ∀ i j z, D.point i z ∈ (D.chart j).source → ∀ v : E,
    coeff i z v =
      adj ((D.frame i (D.point i z))⁻¹ * D.frame j (D.point i z))
        (coeff j (D.change i j z) (fderiv ℝ (D.change i j) z v))

/-- Coordinates of a section in a parallel trivialization. -/
def coordinates (D : FlatBundle M E I G) (u : M → A) (i : I) (z : E) : A :=
  adj ((D.frame i (D.point i z))⁻¹) (u (D.point i z))

structure SmoothSection (D : FlatBundle M E I G) where
  value : M → A
  valued : ∀ x, value x ∈ lieSpace G
  smooth : ∀ i, ContDiff ℝ ∞ (coordinates D value i)

/-- A marked point in each connected component, specified by a locally
constant choice belonging to the component of its argument. -/
structure Marking (D : FlatBundle M E I G) where
  base : M → M
  together : ∀ x : M, ∃ s : Set M, IsPreconnected s ∧ base x ∈ s ∧ x ∈ s
  same_patch : ∀ i (z w : E), base (D.point i z) = base (D.point i w)

/-- A parametrized C¹ arc in one parallel chart, restricted to [0,1]. -/
structure Arc (D : FlatBundle M E I G) (x y : M) where
  index : I
  curve : C(ℝ, E)
  speed : C(ℝ, E)
  tangent : ∀ t : ℝ, HasDerivAt curve (speed t) t
  start : D.point index (curve 0) = x
  finish : D.point index (curve 1) = y

namespace Arc

def incoming (e : Arc D x y) : G := D.frame e.index x

def outgoing (e : Arc D x y) : G := D.frame e.index y

def matrix (e : Arc D x y) : G := e.outgoing * e.incoming⁻¹

def along (e : Arc D x y) (a : OneForm D) (t : ℝ) : A :=
  a.coeff e.index (e.curve t) (e.speed t)

theorem continuous_along (e : Arc D x y) (a : OneForm D) :
    Continuous (e.along a) :=
  ((a.coeff e.index).continuous.comp e.curve.continuous).clm_apply e.speed.continuous

def sample (e : Arc D x y) (a : OneForm D) : C(Time, A) :=
  ⟨fun t => e.along a t.val, (e.continuous_along a).comp continuous_subtype_val⟩

/-- In parallel coordinates the transported integral has ordinary integrand. -/
def period (e : Arc D x y) (a : OneForm D) : A :=
  ∫ t in (0 : ℝ)..1, e.along a t

private theorem period_mem [FiniteDimensional ℝ A] (e : Arc D x y) (a : OneForm D) :
    e.period a ∈ lieSpace G := by
  let L := lieSpace G
  letI : CompleteSpace ↥L := FiniteDimensional.completeSpace ℝ ↥L
  let f : ℝ → ↥L := fun t =>
    ⟨e.along a t, a.valued e.index (e.curve t) (e.speed t)⟩
  have hf : Continuous f := (e.continuous_along a).subtype_mk
    (fun t => a.valued e.index (e.curve t) (e.speed t))
  have hi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable 0 1
  let J : ↥L →L[ℝ] A := L.subtypeL
  have he : J (∫ t in Ioc (0 : ℝ) 1, f t) =
      ∫ t in Ioc (0 : ℝ) 1, J (f t) := (J.integral_comp_comm hi.1).symm
  rw [period, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  change (∫ t in Ioc (0 : ℝ) 1, J (f t)) ∈ L
  rw [← he]
  exact (∫ t in Ioc (0 : ℝ) 1, f t).property

/-- Transport of D+s a in the parallel trivialization of D. -/
def development (e : Arc D x y) (a : OneForm D) (s : ℝ) : A :=
  solution (s • (-(e.sample a))) endTime

/-- Differentiating the transport equation at zero coefficient reduces
the inhomogeneous Volterra equation to the integral of the variation. -/
private theorem development_jet (e : Arc D x y) (a : OneForm D) :
    e.development a 0 = 1 ∧ HasDerivAt (e.development a) (-(e.period a)) 0 := by
  have s0 : solution (0 : C(Time, A)) = 1 := by
    symm
    refine solution_eq_of_ode (0 : C(Time, A)) 1 rfl ?_
    intro t _
    change HasDerivAt (fun _ : ℝ => (1 : A)) ((0 : A) * 1) t
    simpa only [zero_mul] using hasDerivAt_const t (1 : A)
  have cz : (0 : ℝ) • (-(e.sample a)) = (0 : C(Time, A)) := by
    ext t
    change (0 : ℝ) • ((-(e.sample a)) t) = (0 : A)
    exact zero_smul ℝ _
  constructor
  · unfold development
    rw [cz]
    exact congrArg (fun f : C(Time, A) => f endTime) s0
  · have vz (f : C(Time, A)) : volterra 0 f = 0 := by
      ext t
      simp [volterra_apply, NonlinearHodge.PaperGeometry.RelativeHolonomy.extend]
    have hv : solutionVariation (0 : C(Time, A)) (e.sample a) endTime =
        e.period a := by
      have h := solutionVariation_integral (0 : C(Time, A)) (e.sample a)
      rw [vz, zero_add, s0] at h
      rw [h, volterra_apply, mul_one]
      change (∫ t in (0 : ℝ)..1,
        NonlinearHodge.PaperGeometry.RelativeHolonomy.extend (e.sample a) t) =
        ∫ t in (0 : ℝ)..1, e.along a t
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact extend_coe (e.sample a) ⟨t, ht⟩
    have ds : HasDerivAt (fun s : ℝ => s • (-(e.sample a))) (-(e.sample a)) 0 := by
      simpa only [one_smul] using
        (hasDerivAt_id' (0 : ℝ)).smul_const (-(e.sample a))
    have d := (hasFDerivAt_transport ((0 : ℝ) • (-(e.sample a)))).comp_hasDerivAt
      (0 : ℝ) ds
    change HasDerivAt (e.development a)
      (solutionVariation ((0 : ℝ) • (-(e.sample a))) (-(e.sample a)) endTime) 0 at d
    have hn : solutionVariation (0 : C(Time, A)) (-(e.sample a)) =
        -(solutionVariation (0 : C(Time, A)) (e.sample a)) :=
      map_neg (solutionVariation (0 : C(Time, A))) (e.sample a)
    rw [cz, hn] at d
    change HasDerivAt (e.development a)
      (-(solutionVariation 0 (e.sample a) endTime)) 0 at d
    rw [hv] at d
    exact d

def hol (e : Arc D x y) (a : OneForm D) (s : ℝ) : A :=
  rho e.outgoing * e.development a s * rho (e.incoming⁻¹)

/-- Affine transport of an initial adjoint value. -/
def advance (e : Arc D x y) (a : OneForm D) (w : A) : A :=
  adj e.outgoing (adj (e.incoming⁻¹) w + e.period a)

private theorem hol_zero (e : Arc D x y) (a : OneForm D) :
    e.hol a 0 = rho e.matrix := by
  simp only [hol, (e.development_jet a).1, mul_one, matrix, rho_mul]

private theorem hol_derivative (e : Arc D x y) (a : OneForm D) (w : A) :
    HasDerivAt (e.hol a)
      (rho e.matrix * w - e.advance a w * rho e.matrix) 0 := by
  have eq : rho e.matrix * w - e.advance a w * rho e.matrix =
      rho e.outgoing * (-(e.period a)) * rho (e.incoming⁻¹) := by
    rw [matrix, advance, affine_times, mul_neg, neg_mul]
    abel
  rw [eq]
  have d := ((hasDerivAt_const (0 : ℝ) (rho e.outgoing)).mul
    (e.development_jet a).2).mul (hasDerivAt_const (0 : ℝ) (rho (e.incoming⁻¹)))
  simp only [zero_mul, mul_zero, zero_add, add_zero] at d
  exact d

end Arc

/-- Piecewise C¹ paths with chart subdivisions. Concatenation retains
the parametrized pieces because the varied connection may have curvature. -/
inductive Walk (D : FlatBundle M E I G) : M → M → Type (max uA uM uE uI) where
  | stay (x : M) : Walk D x x
  | leg {x y : M} (e : Arc D x y) : Walk D x y
  | cat {x y z : M} (p : Walk D x y) (q : Walk D y z) : Walk D x z

def parallelMatrix : {x y : M} → Walk D x y → G
  | _, _, .stay _ => 1
  | _, _, .leg e => e.matrix
  | _, _, .cat p q => parallelMatrix q * parallelMatrix p

def holonomy (a : OneForm D) : {x y : M} → Walk D x y → ℝ → A
  | _, _, .stay _ => fun _ => 1
  | _, _, .leg e => e.hol a
  | _, _, .cat p q => fun s => holonomy a q s * holonomy a p s

def propagate (a : OneForm D) : {x y : M} → Walk D x y → A → A
  | _, _, .stay _ => fun w => w
  | _, _, .leg e => e.advance a
  | _, _, .cat p q => fun w => propagate a q (propagate a p w)

theorem holonomy_zero (a : OneForm D) (p : Walk D x y) :
    holonomy a p 0 = rho (parallelMatrix p) := by
  induction p with
  | stay => rfl
  | leg e => exact e.hol_zero a
  | cat p q hp hq =>
    simp only [holonomy, parallelMatrix, hp, hq, rho_mul]

private lemma product_variation (P Q u v w : A) :
    (Q * v - w * Q) * P + Q * (P * u - v * P) =
      Q * P * u - w * (Q * P) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- The endpoint formula for a path starting with arbitrary value w.
Right translation gives Ad(T)w minus the affine endpoint, hence -I_a. -/
theorem holonomy_variation (a : OneForm D) (p : Walk D x y) (w : A) :
    HasDerivAt (holonomy a p)
      (rho (parallelMatrix p) * w - propagate a p w * rho (parallelMatrix p)) 0 := by
  induction p generalizing w with
  | stay =>
    change HasDerivAt (fun _ : ℝ => (1 : A)) ((1 : A) * w - w * 1) 0
    rw [one_mul, mul_one, sub_self]
    exact hasDerivAt_const _ _
  | leg e => exact e.hol_derivative a w
  | cat p q hp hq =>
    have d := (hq (propagate a p w)).mul (hp w)
    simp only [holonomy_zero] at d
    rw [product_variation] at d
    exact d

private theorem propagate_injective (a : OneForm D) (p : Walk D x y) :
    Function.Injective (propagate a p) := by
  induction p with
  | stay => exact fun _ _ h => h
  | leg e =>
    intro v w h
    change adj e.outgoing (adj (e.incoming⁻¹) v + e.period a) =
      adj e.outgoing (adj (e.incoming⁻¹) w + e.period a) at h
    exact adj_injective (e.incoming⁻¹)
      (add_right_cancel (adj_injective e.outgoing h))
  | cat p q hp hq => exact hq.comp hp

private theorem propagate_mem [FiniteDimensional ℝ A] (a : OneForm D)
    (p : Walk D x y) (w : A) (hw : w ∈ lieSpace G) :
    propagate a p w ∈ lieSpace G := by
  induction p generalizing w with
  | stay => exact hw
  | leg e =>
    exact adj_mem e.outgoing ((lieSpace G).add_mem
      (adj_mem (e.incoming⁻¹) hw) (e.period_mem a))
  | cat p q hp hq => exact hq (propagate a p w) (hp w hw)

private theorem loop_equiv (a : OneForm D) (p : Walk D x x) (w : A) :
    deriv (holonomy a p) 0 * rho ((parallelMatrix p)⁻¹) =
        adj (parallelMatrix p) w - w ↔ propagate a p w = w := by
  rw [(holonomy_variation a p w).deriv, sub_mul,
    mul_assoc (propagate a p w), rho_mul_inv, mul_one]
  change adj (parallelMatrix p) w - propagate a p w =
    adj (parallelMatrix p) w - w ↔ propagate a p w = w
  constructor
  · intro h
    simpa only [sub_sub_cancel] using
      congrArg (fun r : A => adj (parallelMatrix p) w - r) h
  · intro h
    rw [h]

/-- Covariant integration of an exact form on the individual arcs and
then on arbitrary concatenations. -/
private theorem propagate_exact (a : OneForm D) (u : SmoothSection D)
    (du : ∀ i z, HasFDerivAt (coordinates D u.value i) (a.coeff i z) z)
    (p : Walk D x y) : propagate a p (u.value x) = u.value y := by
  induction p with
  | stay => rfl
  | leg e =>
    have d (t : ℝ) : HasDerivAt ((coordinates D u.value e.index) ∘ e.curve)
        (e.along a t) t :=
      (du e.index (e.curve t)).comp_hasDerivAt t (e.tangent t)
    have hi : IntervalIntegrable (e.along a) volume 0 1 :=
      (e.continuous_along a).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) hi
    change e.period a = coordinates D u.value e.index (e.curve 1) -
      coordinates D u.value e.index (e.curve 0) at h
    unfold coordinates at h
    rw [e.finish, e.start] at h
    rw [propagate, Arc.advance, Arc.incoming, Arc.outgoing, h, add_comm,
      sub_add_cancel, adj_undo]
  | cat p q hp hq =>
    exact (congrArg (propagate a q) hp).trans hq

/-- Straight short extensions in parallel coordinates. -/
def straight (D : FlatBundle M E I G) (i : I) (z v : E) :
    Arc D (D.point i z) (D.point i (z + v)) where
  index := i
  curve := ⟨fun t : ℝ => z + t • v, continuous_const.add (continuous_id.smul continuous_const)⟩
  speed := ⟨fun _ => v, continuous_const⟩
  tangent t := by
    change HasDerivAt (fun s : ℝ => z + s • v) v t
    have d := (hasDerivAt_const t z).add ((hasDerivAt_id' t).smul_const v)
    simp only [zero_add, one_smul] at d
    exact d
  start := by
    change D.point i (z + (0 : ℝ) • v) = D.point i z
    rw [zero_smul, add_zero]
  finish := by
    change D.point i (z + (1 : ℝ) • v) = D.point i (z + v)
    rw [one_smul]

private theorem walk_in_patch (D : FlatBundle M E I G) (i : I)
    (x y : M) (hx : x ∈ (D.chart i).source) (hy : y ∈ (D.chart i).source) :
    Nonempty (Walk D x y) := by
  have ex : D.point i (D.chart i x) = x := (D.chart i).left_inv hx
  have ey : D.point i (D.chart i y) = y := (D.chart i).left_inv hy
  have p := Walk.leg (straight D i (D.chart i x) (D.chart i y - D.chart i x))
  rw [add_comm (D.chart i x), sub_add_cancel, ex, ey] at p
  exact ⟨p⟩

/-- Reachability is open and closed. This supplies outgoing and return
paths on each component. -/
private theorem walk_exists (D : FlatBundle M E I G) {s : Set M}
    (hs : IsPreconnected s) {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    Nonempty (Walk D x y) := by
  classical
  let R : Set M := {z | Nonempty (Walk D x z)}
  have ho : IsOpen R := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    obtain ⟨i, hi⟩ := D.cover z
    obtain ⟨p⟩ : Nonempty (Walk D x z) := hz
    refine Filter.mem_of_superset ((D.chart i).open_source.mem_nhds hi) ?_
    intro w hw
    obtain ⟨q⟩ := walk_in_patch D i z w hi hw
    exact ⟨.cat p q⟩
  have hc : IsOpen Rᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    obtain ⟨i, hi⟩ := D.cover z
    refine Filter.mem_of_superset ((D.chart i).open_source.mem_nhds hi) ?_
    intro w hw hw'
    obtain ⟨p⟩ : Nonempty (Walk D x w) := hw'
    obtain ⟨q⟩ := walk_in_patch D i w z hw hi
    exact hz ⟨.cat p q⟩
  by_contra hn
  have cover : s ⊆ R ∪ Rᶜ := by
    intro z _
    exact Classical.em (z ∈ R)
  have left : (s ∩ R).Nonempty := ⟨x, hx, ⟨.stay x⟩⟩
  have right : (s ∩ Rᶜ).Nonempty := ⟨y, hy, hn⟩
  have h := hs R Rᶜ ho hc cover left right
  simp [Set.inter_assoc] at h

/-- The marking indeed has one value on each connected component. -/
theorem Marking.base_eq_of_preconnected (mark : Marking D) {s : Set M}
    (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s) :
    mark.base x = mark.base y := by
  have along : ∀ {r t : M}, Walk D r t → mark.base r = mark.base t := by
    intro r t c
    induction c with
    | stay => rfl
    | leg e =>
      have h := mark.same_patch e.index (e.curve 0) (e.curve 1)
      rw [e.start, e.finish] at h
      exact h
    | cat p q hp hq => exact hp.trans hq
  obtain ⟨c⟩ := walk_exists D hs hx hy
  exact along c

/-- Differentiating short extensions. Continuity of the form gives a
uniform little-o estimate along the entire segment. -/
private theorem derivative_of_segments (f : E → A) (B : C(E, E →L[ℝ] A)) (z : E)
    (h : ∀ v : E, f (z + v) - f z = ∫ t in (0 : ℝ)..1, B (z + t • v) v) :
    HasFDerivAt f (B z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hw : Tendsto B (𝓝 z) (𝓝 (B z)) := B.continuous.continuousAt
  have hpre : B ⁻¹' Metric.ball (B z) ε ∈ 𝓝 z :=
    hw (Metric.ball_mem_nhds (B z) hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  have hv' : ‖v‖ < δ := by simpa [Metric.mem_ball] using hv
  have cp : Continuous (fun t : ℝ => z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ca : Continuous (fun t : ℝ => B (z + t • v) v) :=
    (B.continuous.comp cp).clm_apply continuous_const
  have cb : Continuous (fun _ : ℝ => B z v) := continuous_const
  have ia : IntervalIntegrable (fun t : ℝ => B (z + t • v) v) volume 0 1 :=
    ca.intervalIntegrable 0 1
  have ib : IntervalIntegrable (fun _ : ℝ => B z v) volume 0 1 :=
    cb.intervalIntegrable 0 1
  have ci : (∫ _t in (0 : ℝ)..1, B z v) = B z v := by
    simp [intervalIntegral.integral_const]
  change ‖f (z + v) - f z - B z v‖ ≤ ε * ‖v‖
  calc
    _ = ‖∫ t in (0 : ℝ)..1, (B (z + t • v) v - B z v)‖ := by
      rw [intervalIntegral.integral_sub ia ib, ci, h v]
    _ ≤ ε * ‖v‖ * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        first
        | exact ht
        | exact ⟨ht.1.le, ht.2⟩
        | rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
          exact ⟨ht.1.le, ht.2⟩
        | rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
          exact ht
      have small : z + t • v ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht'.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht'.2) hv'
      have b : dist (B (z + t • v)) (B z) < ε := hsub small
      rw [dist_eq_norm] at b
      change ‖(B (z + t • v) - B z) v‖ ≤ ε * ‖v‖
      exact ((B (z + t • v) - B z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right b.le (norm_nonneg v))
    _ = ε * ‖v‖ := by simp

/-- Exactness of the infinitesimal variation is equivalent to the
right-translated holonomy derivative being the indicated adjoint
coboundary at every marked point. The inverse matrix multiplying the
derivative is H₀⁻¹ by `holonomy_zero`. In parallel charts the derivative
equation on the left is exactly d_D u = a. -/
theorem exact_iff_holonomy [FiniteDimensional ℝ A]
    (D : FlatBundle M E I G) (mark : Marking D) (a : OneForm D) :
    (∃ u : SmoothSection D, ∀ i z,
      HasFDerivAt (coordinates D u.value i) (a.coeff i z) z) ↔
    ∀ b ∈ Set.range mark.base, ∃ v : ↥(lieSpace G), ∀ γ : Walk D b b,
      deriv (holonomy a γ) 0 * rho ((parallelMatrix γ)⁻¹) =
        adj (parallelMatrix γ) v.val - v.val := by
  classical
  constructor
  · rintro ⟨u, du⟩ b _
    refine ⟨⟨u.value b, u.valued b⟩, ?_⟩
    intro γ
    exact (loop_equiv a γ (u.value b)).mpr (propagate_exact a u du γ)
  · intro h
    have witness : ∀ b : M, ∃ v : ↥(lieSpace G), b ∈ Set.range mark.base →
        ∀ γ : Walk D b b, propagate a γ v.val = v.val := by
      intro b
      by_cases hb : b ∈ Set.range mark.base
      · obtain ⟨v, hv⟩ := h b hb
        exact ⟨v, fun _ γ => (loop_equiv a γ v.val).mp (hv γ)⟩
      · exact ⟨0, fun hb' => False.elim (hb hb')⟩
    let v : M → ↥(lieSpace G) := fun b => Classical.choose (witness b)
    have fixed (b : M) (hb : b ∈ Set.range mark.base) (γ : Walk D b b) :
        propagate a γ (v b).val = (v b).val :=
      Classical.choose_spec (witness b) hb γ
    have there (x : M) : Nonempty (Walk D (mark.base x) x) := by
      obtain ⟨s, hs, hb, hx⟩ := mark.together x
      exact walk_exists D hs hb hx
    have returning (x : M) : Nonempty (Walk D x (mark.base x)) := by
      obtain ⟨s, hs, hb, hx⟩ := mark.together x
      exact walk_exists D hs hx hb
    let go (x : M) := Classical.choice (there x)
    let back (x : M) := Classical.choice (returning x)
    let u : M → A := fun x => propagate a (go x) (v (mark.base x)).val
    have valued (x : M) : u x ∈ lieSpace G :=
      propagate_mem a (go x) _ (v (mark.base x)).property
    -- Closing two outgoing paths with the same return path proves
    -- independence by injectivity of affine transport on that path.
    have endpoint (b y : M) (hb : b = mark.base y) (p : Walk D b y) :
        propagate a p (v b).val = u y := by
      subst b
      apply propagate_injective a (back y)
      have hm : mark.base y ∈ Set.range mark.base := ⟨y, rfl⟩
      exact (fixed _ hm (.cat p (back y))).trans
        (fixed _ hm (.cat (go y) (back y))).symm
    have du (i : I) (z : E) :
        HasFDerivAt (coordinates D u i) (a.coeff i z) z := by
      apply derivative_of_segments (coordinates D u i) (a.coeff i) z
      intro d
      let e := straight D i z d
      have step : adj (D.frame i (D.point i (z + d)))
          (coordinates D u i z + e.period a) = u (D.point i (z + d)) :=
        endpoint _ _ (mark.same_patch i z (z + d))
          (.cat (go (D.point i z)) (.leg e))
      have loc : coordinates D u i (z + d) = coordinates D u i z + e.period a := by
        change adj ((D.frame i (D.point i (z + d)))⁻¹) (u (D.point i (z + d))) = _
        rw [← step, ← adj_mul, inv_mul_cancel, adj_one]
      change coordinates D u i (z + d) - coordinates D u i z = e.period a
      rw [loc, add_sub_cancel_left]
    -- Smoothness follows because the derivative is the given smooth form.
    have smooth (i : I) : ContDiff ℝ ∞ (coordinates D u i) := by
      refine contDiff_infty_iff_fderiv.mpr ⟨fun z => (du i z).differentiableAt, ?_⟩
      have df : fderiv ℝ (coordinates D u i) = fun z => a.coeff i z :=
        funext fun z => (du i z).fderiv
      rw [df]
      exact a.smooth i
    exact ⟨⟨u, valued, smooth⟩, du⟩

end

end NzLean.VariationNonabelianHodgeStructure.HolonomyDetectsGaugeExactness
