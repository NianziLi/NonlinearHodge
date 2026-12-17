import ComplexFiberBundle.Geometry.PeriodMaps.LinearDifferentialCoefficients
import ComplexFiberBundle.Geometry.PeriodMaps.LinearCompactFamilies
import ComplexFiberBundle.Geometry.PeriodMaps.DiskAlgebraEstimate
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod
namespace Cohomology

variable {n : ℕ}

open RelativeCurve RelativeDifferential
variable {C : Type} [TopologicalSpace C] [ChartedSpace (Coord 1) C]
  [IsManifold 𝓘(ℂ, Coord 1) ∞ C] [CompactSpace C]


open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

/-- A scaled closed disk lying in a projection chart of the curve. -/
structure ChartDisk (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C] where
  center : C
  a : CurveChart center
  r : ℂ
  nr : r ≠ 0
  inside : ∀ z ∈ Disk, ((0 : Coord 0), (a.c center).2 + r*z) ∈ a.c.target

namespace ChartDisk

variable (d : ChartDisk C)

def param (z : ℂ) : C := d.a.c.symm (0,(d.a.c d.center).2 + d.r*z)
def reader (x : C) : ℂ := ((d.a.c x).2 - (d.a.c d.center).2) / d.r
def inner : Set C := {x | x ∈ d.a.c.source ∧ ‖d.reader x‖ < 1/2}

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem param_reader {x : C} (hx : x ∈ d.a.c.source) : d.param (d.reader x) = x := by
  have h : ((0:Coord 0),(d.a.c d.center).2 + d.r * d.reader x) = d.a.c x := by
    apply Prod.ext (Subsingleton.elim _ _)
    change _ + _ * d.reader x = _
    rw [reader,mul_div_cancel₀ _ d.nr,add_sub_cancel]
  unfold param
  rw [h,d.a.c.left_inv hx]

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem in_source (z : ℂ) (hz : z ∈ Disk) : d.param z ∈ d.a.c.source :=
  d.a.c.map_target (d.inside z hz)

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem open_inner : IsOpen d.inner := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hr⟩
  have h : ContinuousAt d.reader x :=
    ((d.a.c.continuousAt hx).snd.sub continuousAt_const).div_const _
  exact inter_mem (d.a.c.open_source.mem_nhds hx) (h.norm.eventually (gt_mem_nhds hr))

omit [CompactSpace C] in
theorem exists_inner (x : C) : ∃ d : ChartDisk C, x ∈ d.inner := by
  obtain ⟨a⟩ := chart_exists x
  obtain ⟨t,ht,h⟩ := Metric.mem_nhds_iff.mp (a.c.open_target.mem_nhds (a.c.map_source a.mem))
  let r : ℂ := (↑(t / 2) : ℂ)
  have hr : ‖r‖ = t/2 := by
    rw [show r = (↑(t / 2) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hn : r ≠ 0 := norm_pos_iff.mp (hr.symm ▸ (show 0 < t / 2 by positivity))
  have hs : ∀ z ∈ Disk, ((0 : Coord 0), (a.c x).2 + r*z) ∈ a.c.target := by
    intro z hz
    apply h
    have hz' : ‖z‖ ≤ 1 := by simpa only [Disk,Metric.mem_closedBall,dist_zero_right] using hz
    have hz0 : (a.c x).1 = 0 := Subsingleton.elim _ _
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist (0:Coord 0) (a.c x).1) (dist ((a.c x).2 + r*z) (a.c x).2) < t
    rw [hz0,dist_self,dist_eq_norm,add_sub_cancel_left,norm_mul,hr]
    exact max_lt ht (by nlinarith)
  refine ⟨⟨x,a,r,hn,hs⟩,a.mem,?_⟩
  change ‖((a.c x).2 - (a.c x).2)/r‖ < 1/2
  simp

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem param_hol {z : ℂ} (hz : z ∈ Disk) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Coord 1) d.param z := by
  let g := fun t : ℂ => ((0:Coord 0),(d.a.c d.center).2 + d.r*t)
  have hg : DifferentiableAt ℂ g z := by unfold g; fun_prop
  exact (d.a.diff.mdifferentiableAt_symm (d.inside z hz)).comp z
    (mdifferentiableAt_iff_differentiableAt.mpr hg)

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem disk_coeff (w : CurveDifferentials C) :
    ∃ f : DiskAlgebra, ∀ z, ‖z‖ ≤ 1 → eval z f = w.coeff d.center d.a (d.param z) := by
  apply disk_of_hol (f := w.coeff d.center d.a ∘ d.param)
  intro z hz
  have hz' : z ∈ Disk := by simpa [Disk] using hz
  have h := ((analyticGerms_iff _ _ _).mp (w.hol _ _ _ trivial (d.in_source z hz'))).self_of_nhds
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((h.mdifferentiableAt (by simp)).comp z (d.param_hol hz'))

def values (u : FormsKer C) := (d.disk_coeff (form u)).choose

omit [CompactSpace C] in
theorem values_eval (u : FormsKer C) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    eval z (d.values u) = (form u).coeff d.center d.a (d.param z) :=
  (d.disk_coeff (form u)).choose_spec z hz

theorem eval_coeff (u : FormsKer C) (z : ℂ) (hz : z ∈ Disk) :
    (d.values u).val ⟨z,hz⟩ = coeffLinear d.center d.a (d.param z) (d.in_source z hz) u := by
  rw [← eval_mem hz]
  exact d.values_eval u z (by simpa [Disk] using hz)

def valuesLinear : FormsKer C →ₗ[ℂ] DiskAlgebra where
  toFun := d.values
  map_add' u v := by
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨z,hz⟩
    change (d.values (u + v)).val ⟨z,hz⟩ = (d.values u).val ⟨z,hz⟩ + (d.values v).val ⟨z,hz⟩
    rw [d.eval_coeff,d.eval_coeff,d.eval_coeff,map_add]
  map_smul' a u := by
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨z,hz⟩
    change (d.values (a • u)).val ⟨z,hz⟩ = a • (d.values u).val ⟨z,hz⟩
    rw [d.eval_coeff,d.eval_coeff,map_smul]

theorem cover : ∃ S : Finset (ChartDisk C), ∀ x : C, ∃ e : S, x ∈ e.val.inner := by
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun d : ChartDisk C => d.inner) (fun d => d.open_inner) (by
      intro x _
      exact mem_iUnion.mpr (exists_inner x))
  refine ⟨S,fun x => ?_⟩
  obtain ⟨e,he⟩ := mem_iUnion.mp (hS (mem_univ x))
  obtain ⟨h,hx⟩ := mem_iUnion.mp he
  exact ⟨⟨e,h⟩,hx⟩

omit [CompactSpace C] in
theorem transition_continuous (b : ChartDisk C) {x : C} (hd : x ∈ d.a.c.source)
    (hb : x ∈ b.a.c.source) :
    ContinuousAt (d.a.deriv (fun p => (b.a.c p).2)) x := by
  let _ : IsManifold 𝓘(ℂ, Coord 1) 1 C := IsManifold.of_le (n := ∞) (by simp)
  have h : analyticGerms (Coord 1) x ↑(fun p => (b.a.c p).2) := by
    apply RelativeCurve.germ_of_mdiff
    filter_upwards [b.a.c.open_source.eventually_mem hb] with p hp
    exact b.a.vertical_diff hp
  exact ((analyticGerms_iff _ _ _).mp (d.a.deriv_analytic_of_mem hd h)).self_of_nhds.continuousAt

def half : C(↥Disk,ℂ) := ⟨fun z => z.val/2,by fun_prop⟩

theorem half_inside (z : ↥Disk) : ‖half z‖ < 1 := by
  have h : ‖z.val‖ ≤ 1 := by simpa only [Disk,Metric.mem_closedBall,dist_zero_right] using z.property
  change ‖z.val / 2‖ < 1
  rw [norm_div,Complex.norm_ofNat]
  linarith

def halfMap : DiskAlgebra →L[ℂ] C(↥Disk,ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ (⟨fun z => ⟨half z, by simpa [Disk] using (half_inside z).le⟩,
    half.continuous.subtype_mk (fun z => by simpa [Disk] using (half_inside z).le)⟩ : C(↥Disk,↥Disk))).comp diskSpace.subtypeL

theorem half_eval (u : DiskAlgebra) (z : ↥Disk) : halfMap u z = eval (half z) u :=
  (eval_mem (show half z ∈ Disk from by simpa [Disk] using (half_inside z).le) u).symm

theorem compact_half : IsCompactOperator halfMap := compact_eval half half_inside _ half_eval

variable (S : Finset (ChartDisk C)) (hS : ∀ x : C, ∃ e : S, x ∈ e.val.inner)

def vector : FormsKer C →ₗ[ℂ] (S → DiskAlgebra) := LinearMap.pi fun e : S => e.val.valuesLinear

def shrink : (S → DiskAlgebra) →L[ℂ] (S → C(↥Disk,ℂ)) :=
  ContinuousLinearMap.pi fun e : S => halfMap.comp (ContinuousLinearMap.proj e)

omit [IsManifold 𝓘(ℂ, Coord 1) ∞ C] [CompactSpace C] in
theorem compact_shrink : IsCompactOperator (shrink S) :=
  compact_pi _ (fun e => compact_half.comp_clm
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : S => DiskAlgebra) e))

theorem inner_bound (e : S) {x : C} (hx : x ∈ e.val.inner) (u : FormsKer C) :
    ‖(form u).coeff e.val.center e.val.a x‖ ≤ ‖shrink S (vector S u)‖ := by
  let b := e.val
  have hr : ‖b.reader x‖ < 1/2 := hx.2
  have hn : ‖2 * b.reader x‖ ≤ 1 := by rw [norm_mul,Complex.norm_ofNat]; linarith
  let z : ↥Disk := ⟨2 * b.reader x,by simpa [Disk] using hn⟩
  have hz : half z = b.reader x := by change (2 * b.reader x) / 2 = _; ring
  have hv : shrink S (vector S u) e z = (form u).coeff b.center b.a x := by
    change halfMap (b.values u) z = _
    rw [half_eval,hz,b.values_eval u _ (by linarith),b.param_reader hx.1]
  rw [← hv]
  exact ((shrink S (vector S u) e).norm_coe_le_norm z).trans
    (norm_le_pi_norm (shrink S (vector S u)) e)

include hS in
theorem local_bound (z : ↥Disk) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 z.val, ∀ u : FormsKer C,
      ‖(form u).coeff d.center d.a (d.param t)‖ ≤ M * ‖shrink S (vector S u)‖ := by
  obtain ⟨e,he⟩ := hS (d.param z.val)
  let b := e.val
  let g := d.a.deriv (fun p => (b.a.c p).2)
  have hg : ContinuousAt g (d.param z.val) := d.transition_continuous b (d.in_source _ z.property) he.1
  have hc := (d.param_hol z.property).continuousAt
  refine ⟨‖g (d.param z.val)‖+1,?_⟩
  filter_upwards [hc.eventually (b.open_inner.eventually_mem he),
    hc.eventually (d.a.c.open_source.eventually_mem (d.in_source _ z.property)),
    hc.eventually (hg.norm.eventually (gt_mem_nhds (lt_add_one _)))] with t ht ht' ht'' u
  rw [(form u).change d.center d.a b.center b.a _ trivial ht' ht.1,norm_mul]
  exact mul_le_mul ht''.le (inner_bound S e ht u) (norm_nonneg _) (by positivity)

include hS in
theorem global_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : FormsKer C, ‖d.values u‖ ≤ M * ‖shrink S (vector S u)‖ := by
  choose c hc using d.local_bound S hS
  let U := fun z : ↥Disk => interior {t : ℂ | ∀ u : FormsKer C,
    ‖(form u).coeff d.center d.a (d.param t)‖ ≤ c z * ‖shrink S (vector S u)‖}
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0:ℂ) 1).elim_finite_subcover U
    (fun _ => isOpen_interior)
    (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩,mem_interior_iff_mem_nhds.mpr (hc ⟨t,ht⟩)⟩)
  obtain ⟨M,hM⟩ := (J.finite_toSet.image c).bddAbove
  refine ⟨max M 0,le_max_right _ _,fun u => norm_le (by positivity) ?_⟩
  intro t ht
  have ht' : t ∈ Disk := by simpa [Disk] using ht
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ ht')
  obtain ⟨hj,h⟩ := mem_iUnion.mp hz
  rw [d.values_eval u t ht]
  exact (interior_subset h u).trans
    (mul_le_mul_of_nonneg_right ((hM ⟨z,hj,rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))

include hS in
theorem vector_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ u : FormsKer C, ‖vector S u‖ ≤ M * ‖shrink S (vector S u)‖ := by
  choose c hc H using fun e : S => e.val.global_bound S hS
  obtain ⟨M,hM⟩ := (finite_range c).bddAbove
  refine ⟨max M 1,by positivity,fun u => (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  exact fun e => (H e u).trans
    (mul_le_mul_of_nonneg_right ((hM ⟨e,rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))

include hS in
theorem vector_injective : Function.Injective (vector S) := by
  intro u v h
  apply form_injective
  apply Omega.ext
  intro x a z _ hz
  obtain ⟨e,he⟩ := hS z
  let b := e.val
  rw [(form u).change x a b.center b.a z trivial hz he.1,
    (form v).change x a b.center b.a z trivial hz he.1]
  have hh : b.values u = b.values v := congrFun h e
  have hn : ‖b.reader z‖ ≤ 1 := by have : ‖b.reader z‖ < 1/2 := he.2; linarith
  have hv := congrArg (eval (b.reader z)) hh
  rw [b.values_eval u _ hn,b.values_eval v _ hn,b.param_reader he.1] at hv
  rw [hv]

end ChartDisk

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
