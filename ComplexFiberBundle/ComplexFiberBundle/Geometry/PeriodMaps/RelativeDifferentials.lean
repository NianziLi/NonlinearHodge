import ComplexFiberBundle.Geometry.PeriodMaps.RelativeConnectingImage
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurveCoordinateLaw

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct ContDiff
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

namespace RelativeDifferential

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X S : Type} [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X]
  [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
  {f : X → S}
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable {U V : Opens X}

abbrev basic (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (f : X → S) := invCoeff f (analyticGerms E) (analyticCoordinates E)

abbrev Primitives (D E : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    (f : X → S) (U : Opens X) := LocalPrimitives (basic E f) (oxCoeff D X) U

abbrev Classes (D E : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    (f : X → S) (U : Opens X) := LocalPrimitives.Forms (basic E f) (oxCoeff D X) U

/-- A relative holomorphic one-form: analytic coefficients on every
projection chart, transforming by the vertical Jacobian on each overlap.
Coefficients off their domains are extended by zero. -/
structure Omega (D E : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    (f : X → S) (U : Opens X) where
  coeff : (x : X) → Projection D E f x → X → ℂ
  support : ∀ x a z, ¬(z ∈ U ∧ z ∈ a.c.source) → coeff x a z = 0
  hol : ∀ x a z, z ∈ U → z ∈ a.c.source → analyticGerms D z ↑(coeff x a)
  change : ∀ x (a : Projection D E f x) y (b : Projection D E f y) z,
    z ∈ U → z ∈ a.c.source → z ∈ b.c.source →
    coeff x a z = a.deriv (fun t => (b.c t).2) z * coeff y b z

variable {x y z : X}

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
  [IsManifold 𝓘(ℂ,E) 1 S] in
@[ext]
theorem Omega.ext {u v : Omega D E f U} (he : ∀ x (a : Projection D E f x) z,
    z ∈ U → z ∈ a.c.source → u.coeff x a z = v.coeff x a z) : u = v := by
  have h : u.coeff = v.coeff := by
    funext x a z
    by_cases hz : z ∈ U ∧ z ∈ a.c.source
    · exact he x a z hz.1 hz.2
    rw [u.support x a z hz,v.support x a z hz]
  cases u
  cases v
  cases h
  rfl

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
private theorem hol_near {v : X → ℂ} (hv : v ∈ oxCoeff D X z) :
    ∀ᶠ t in 𝓝 z, v ∈ oxCoeff D X t :=
  (show ∀ᶠ t in 𝓝 z, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ v t from hv).eventually_nhds

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
theorem same_deriv (a : Projection D E f x) (ha : z ∈ a.c.source)
    {u v : X → ℂ} (hu : u ∈ oxCoeff D X z) (hv : v ∈ oxCoeff D X z) :
    u - v ∈ basic E f z ↔ a.deriv u =ᶠ[𝓝 z] a.deriv v := by
  have sub := a.deriv_sub_of_mem ha ((oxCoeff_iff D z u).mp hu) ((oxCoeff_iff D z v).mp hv)
  have ker := a.deriv_kernel_of_mem ha ((oxCoeff_iff D z _).mp ((oxCoeff D X z).sub_mem hu hv))
  change u - v ∈ invCoeff f (analyticGerms E) (analyticCoordinates E) z ↔ _
  rw [← ker]
  constructor
  · intro h
    filter_upwards [sub.symm.trans h] with y hy
    exact sub_eq_zero.mp hy
  · intro h
    apply sub.trans
    filter_upwards [h] with y hy
    exact sub_eq_zero.mpr hy

def differentiated (p : Primitives D E f U) (x : X) (a : Projection D E f x) (z : X) : ℂ := by
  classical
  exact if z ∈ U ∧ z ∈ a.c.source then a.deriv (p.code.rep z) z else 0

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
  [IsManifold 𝓘(ℂ,E) 1 S] in
theorem differentiated_apply (p : Primitives D E f U) (a : Projection D E f x)
    (hz : z ∈ U) (ha : z ∈ a.c.source) :
    differentiated p x a z = a.deriv (p.code.rep z) z := by
  simp [differentiated,hz,ha]

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
include hf in
theorem differentiated_germ (p : Primitives D E f U) (a : Projection D E f x)
    (hz : z ∈ U) (ha : z ∈ a.c.source) :
    differentiated p x a =ᶠ[𝓝 z] a.deriv (p.code.rep z) := by
  obtain ⟨v,hv⟩ := LocalPrimitives.local_rep (analyticToOx E D hf) p z hz
  have h := hv.self_of_nhds
  apply EventuallyEq.trans _ ((same_deriv a ha (p.reg z hz) h.1).mp h.2).symm
  filter_upwards [hv,U.isOpen.eventually_mem hz,a.c.open_source.eventually_mem ha] with t ht ht' ht''
  rw [differentiated_apply p a ht' ht'']
  exact ((same_deriv a ht'' (p.reg t ht') ht.1).mp ht.2).eq_of_nhds

def differential (p : Primitives D E f U) : Omega D E f U where
  coeff := differentiated p
  support := by
    intro x a z h
    simp [differentiated,h]
  hol := by
    intro x a z hz ha
    rw [Germ.coe_eq.mpr (differentiated_germ hf p a hz ha)]
    exact a.deriv_analytic_of_mem ha ((oxCoeff_iff D z _).mp (p.reg z hz))
  change := by
    intro x a y b z hz ha hb
    rw [differentiated_apply p a hz ha,differentiated_apply p b hz hb]
    exact (a.deriv_change b ha hb ((oxCoeff_iff D z _).mp (p.reg z hz))).eq_of_nhds

/-- Differentiation is independent of all choices of local primitives. -/
def dRel (U : Opens X) : Classes D E f U → Omega D E f U := by
  apply Quotient.lift (differential hf)
  intro p q hpq
  apply Omega.ext
  intro x a z hz ha
  change differentiated p x a z = differentiated q x a z
  rw [differentiated_apply p a hz ha,differentiated_apply q a hz ha]
  exact ((same_deriv a ha (q.reg z hz) (p.reg z hz)).mp (hpq z hz)).symm.eq_of_nhds

include surj dim in
theorem dRel_injective (U : Opens X) : Function.Injective (dRel hf U) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro p q e
  apply Quotient.sound
  change LocalPrimitives.Same p q
  intro z hz
  obtain ⟨a⟩ := Projection.exists_chart hf (surj z) dim
  have h : differentiated p z a = differentiated q z a :=
    congrArg (fun w => w.coeff z a) e
  exact (same_deriv a a.mem (q.reg z hz) (p.reg z hz)).mpr
    ((differentiated_germ hf q a hz a.mem).symm.trans
      (h ▸ differentiated_germ hf p a hz a.mem))

omit [IsManifold 𝓘(ℂ,E) 1 S] in
include hf surj dim in
/-- A holomorphic one-form has a primitive on a neighborhood, simultaneously
in all projection charts through all points of that neighborhood. -/
theorem has_primitive (w : Omega D E f U) (hz : z ∈ U) :
    ∃ v : X → ℂ, ∀ᶠ t in 𝓝 z, v ∈ oxCoeff D X t ∧
      ∀ x (a : Projection D E f x), t ∈ a.c.source → a.deriv v t = w.coeff x a t := by
  obtain ⟨b⟩ := Projection.exists_chart hf (surj z) dim
  obtain ⟨v,hv,he⟩ := b.deriv_surj (w.hol z b z hz b.mem)
  refine ⟨v,?_⟩
  filter_upwards [hol_near ((oxCoeff_iff D z v).mpr hv),he,U.isOpen.eventually_mem hz,
    b.c.open_source.eventually_mem b.mem] with t ht he' hU hb
  refine ⟨ht,fun x a ha => ?_⟩
  rw [w.change x a z b t hU ha hb,← he']
  exact (a.deriv_change b ha hb ((oxCoeff_iff D t v).mp ht)).eq_of_nhds

include surj dim in
theorem dRel_surjective (U : Opens X) : Function.Surjective (dRel hf U) := by
  classical
  intro w
  have hh (z : X) : ∃ v : X → ℂ, z ∈ U → ∀ᶠ t in 𝓝 z, v ∈ oxCoeff D X t ∧
      ∀ x (a : Projection D E f x), t ∈ a.c.source → a.deriv v t = w.coeff x a t := by
    by_cases hz : z ∈ U
    · obtain ⟨v,hv⟩ := has_primitive hf surj dim w hz
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose r hr using hh
  let p : Primitives D E f U :=
    { code :=
        { rep := r
          lift := by
            intro z hz
            refine ⟨r z,?_⟩
            filter_upwards [(hr z hz).eventually_nhds,U.isOpen.eventually_mem hz] with y hy hy'
            obtain ⟨a⟩ := Projection.exists_chart hf (surj y) dim
            have h := hr y hy'
            apply (same_deriv a a.mem h.self_of_nhds.1 hy.self_of_nhds.1).mpr
            filter_upwards [h,hy,a.c.open_source.eventually_mem a.mem] with t ht ht' ha
            exact (ht.2 y a ha).trans (ht'.2 y a ha).symm }
      reg := fun z hz => (hr z hz).self_of_nhds.1 }
  refine ⟨LocalPrimitives.form p, ?_⟩
  apply Omega.ext
  intro x a z hz ha
  exact (differentiated_apply p a hz ha).trans ((hr z hz).self_of_nhds.2 x a ha)

/-- Identification of the quotient sheaf O_X / f⁻¹ O_S with the
relative holomorphic differentials, proved over arbitrary open subsets. -/
def poincare (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E) (U : Opens X) : Classes D E f U ≃ Omega D E f U :=
  Equiv.ofBijective (dRel hf U)
    ⟨dRel_injective hf surj dim U,dRel_surjective hf surj dim U⟩

def Omega.res (i : V ≤ U) (w : Omega D E f U) : Omega D E f V := by
  classical
  refine ⟨fun x a z => if z ∈ V then w.coeff x a z else 0,?_,?_,?_⟩
  · intro x a z hz
    by_cases h : z ∈ V
    · exact (ite_eq_left h).trans (w.support x a z (fun ht => hz ⟨h,ht.2⟩))
    exact ite_eq_right h
  · intro x a z hz ha
    have h : (fun t => if t ∈ V then w.coeff x a t else 0) =ᶠ[𝓝 z] w.coeff x a :=
      (V.isOpen.eventually_mem hz).mono fun _ ht => ite_eq_left ht
    rw [Germ.coe_eq.mpr h]
    exact w.hol x a z (i hz) ha
  · intro x a y b z hz ha hb
    simp only [ite_eq_left hz]
    exact w.change x a y b z (i hz) ha hb

theorem dRel_res (i : V ≤ U) (u : Classes D E f U) :
    Omega.res i (dRel hf U u) = dRel hf V (LocalPrimitives.restrict i u) := by
  classical
  refine Quotient.inductionOn u ?_
  intro p
  apply Omega.ext
  intro x a z hz ha
  change (if z ∈ V then differentiated p x a z else 0) =
    differentiated (U := V) (D := D) (E := E) (f := f)
      ⟨trim i p.code, fun t ht => p.reg t (i ht)⟩ x a z
  rw [ite_eq_left hz,differentiated_apply p a (i hz) ha,differentiated_apply _ a hz ha]
  rfl

theorem poincare_res (i : V ≤ U) (w : Omega D E f U) :
    (poincare hf surj dim V).symm (Omega.res i w) =
      LocalPrimitives.restrict i ((poincare hf surj dim U).symm w) := by
  apply (poincare hf surj dim V).injective
  rw [Equiv.apply_symm_apply]
  exact (congrArg (Omega.res i) ((poincare hf surj dim U).apply_symm_apply w).symm).trans
    (dRel_res hf i _)

end RelativeDifferential

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
