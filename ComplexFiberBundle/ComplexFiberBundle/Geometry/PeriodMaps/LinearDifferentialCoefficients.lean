import ComplexFiberBundle.Geometry.PeriodMaps.CoefficientSpaces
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

abbrev FormsKer (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C] :=
  LinearMap.ker (projection 1 C)

abbrev Atlas (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C] :=
  LocalPrimitives (complexCoeff C) (oxCoeff (Coord 1) C) ⊤

abbrev CurveChart {C : Type} [TopologicalSpace C] [ChartedSpace (Coord 1) C] (z : C) :=
  Projection (Coord 1) (Coord 0) (pointMap C) z

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem atlas_exists (u : FormsKer C) :
    ∃ p : Atlas C, cls _ p.code = u.val := by
  have h : (complexToOx 1 C).mapHOne ⊤ u.val = zeroO 1 C :=
    (LinearMap.mem_ker.mp u.property).trans (cls_zero _).symm
  exact LocalPrimitives.primitive_of_zero (complexToOx 1 C) _ h.symm

def atlas (u : FormsKer C) : Atlas C := (atlas_exists u).choose

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem atlas_class (u : FormsKer C) : cls _ (atlas u).code = u.val :=
  (atlas_exists u).choose_spec

omit [CompactSpace C] in
theorem form_exists {K : Cech.Coeff C ℂ} (hK : K = basic (Coord 0) (pointMap C))
    (p : LocalPrimitives K (oxCoeff (Coord 1) C) ⊤) :
    ∃ w : CurveDifferentials C, ∀ x (a : CurveChart x) z,
      z ∈ a.c.source → w.coeff x a z = a.deriv (p.code.rep z) z := by
  subst K
  let _ : IsManifold 𝓘(ℂ, Coord 1) 1 C := IsManifold.of_le (n := ∞) (by simp)
  have hf : ContMDiff 𝓘(ℂ, Coord 1) 𝓘(ℂ, Coord 0) ⊤ (pointMap C) := contMDiff_const
  exact ⟨differential hf p,fun _ a _ hz => differentiated_apply p a trivial hz⟩

def form (u : FormsKer C) : CurveDifferentials C := (form_exists basic_point (atlas u)).choose

omit [CompactSpace C] in
theorem form_eval (u : FormsKer C) (x : C) (a : CurveChart x) (z : C) (hz : z ∈ a.c.source) :
    (form u).coeff x a z = a.deriv ((atlas u).code.rep z) z :=
  (form_exists basic_point (atlas u)).choose_spec x a z hz

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] [ChartedSpace (Coord 1) C] in
theorem basic_mem {v : C → ℂ} {z : C} :
    v ∈ complexCoeff C z ↔ v ∈ basic (Coord 0) (pointMap C) z := by rw [basic_point]

theorem form_independent (u : FormsKer C) (p : Atlas C) (hp : cls _ p.code = u.val)
    (x : C) (a : CurveChart x) (z : C) (hz : z ∈ a.c.source) :
    (form u).coeff x a z = a.deriv (p.code.rep z) z := by
  have h : LocalPrimitives.form p = LocalPrimitives.form (atlas u) :=
    connecting_injective (hp.trans (atlas_class u).symm)
  have e : LocalPrimitives.Same p (atlas u) := Quotient.exact h
  have he := e z trivial
  rw [basic_mem] at he
  rw [form_eval u x a z hz]
  exact ((same_deriv a hz ((atlas u).reg z trivial) (p.reg z trivial)).mp he).eq_of_nhds

omit [CompactSpace C] [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
theorem primitive_diff (p : Atlas C) {x : C} (a : CurveChart x) {z : C} (hz : z ∈ a.c.source) :
    DifferentiableAt ℂ (p.code.rep z ∘ a.c.symm) (a.c z) :=
  (a.analytic_coord_of_mem hz ((oxCoeff_iff _ _ _).mp (p.reg z trivial))).differentiableAt

def coeffLinear (x : C) (a : CurveChart x) (z : C) (hz : z ∈ a.c.source) :
    FormsKer C →ₗ[ℂ] ℂ where
  toFun u := (form u).coeff x a z
  map_add' u v := by
    let p := atlas u
    let q := atlas v
    let r : Atlas C := ⟨sumCode _ p.code q.code, fun y hy =>
      (oxCoeff _ _ y).add_mem (p.reg y hy) (q.reg y hy)⟩
    have h : cls _ r.code = (u + v).val :=
      (cls_add _ p.code q.code).trans (congrArg₂ (· + ·) (atlas_class u) (atlas_class v))
    rw [form_independent _ _ h x a z hz,form_eval u x a z hz,form_eval v x a z hz]
    change fderiv ℂ ((p.code.rep z ∘ a.c.symm) + (q.code.rep z ∘ a.c.symm)) (a.c z) (0,1) = _
    rw [fderiv_add (primitive_diff p a hz) (primitive_diff q a hz)]
    rfl
  map_smul' c u := by
    let p := atlas u
    let r : Atlas C := ⟨scaleCode _ c p.code, fun y hy =>
      Scalable.stable y c _ (p.reg y hy)⟩
    have h : cls _ r.code = (c • u).val :=
      (cls_smul _ c p.code).trans (congrArg (c • ·) (atlas_class u))
    rw [form_independent _ _ h x a z hz,form_eval u x a z hz]
    change fderiv ℂ (c • (p.code.rep z ∘ a.c.symm)) (a.c z) (0,1) = _
    rw [fderiv_const_smul (primitive_diff p a hz) c]
    rfl

omit [CompactSpace C] in
theorem chart_exists (x : C) : Nonempty (CurveChart x) := by
  let _ : IsManifold 𝓘(ℂ, Coord 1) 1 C := IsManifold.of_le (n := ∞) (by simp)
  have hf : ContMDiff 𝓘(ℂ, Coord 1) 𝓘(ℂ, Coord 0) ⊤ (pointMap C) := contMDiff_const
  exact Projection.exists_chart hf
    (fun _ => ⟨0,@Subsingleton.elim (Coord 0) _ _ _⟩) (by simp [Coord])

omit [CompactSpace C] in
theorem form_injective : Function.Injective (form (C := C)) := by
  intro u v h
  apply Subtype.ext
  rw [← atlas_class u,← atlas_class v]
  apply congrArg LocalPrimitives.delta (a₁ := LocalPrimitives.form (atlas u))
    (a₂ := LocalPrimitives.form (atlas v))
  apply Quotient.sound
  change LocalPrimitives.Same (atlas u) (atlas v)
  intro z _
  obtain ⟨a⟩ := chart_exists z
  rw [basic_mem]
  apply (same_deriv a a.mem ((atlas v).reg z trivial) ((atlas u).reg z trivial)).mpr
  have germ (w : FormsKer C) :
      (form w).coeff z a =ᶠ[𝓝 z] a.deriv ((atlas w).code.rep z) := by
    obtain ⟨b,hb⟩ := LocalPrimitives.local_rep (complexToOx 1 C) (atlas w) z trivial
    have h₁ := hb.self_of_nhds
    have h₂ := h₁.2
    rw [basic_mem] at h₂
    apply EventuallyEq.trans _ ((same_deriv a a.mem ((atlas w).reg z trivial) h₁.1).mp h₂).symm
    filter_upwards [hb,a.c.open_source.eventually_mem a.mem] with y hy hy'
    rw [form_eval w z a y hy']
    have h₃ := hy.2
    rw [basic_mem] at h₃
    exact ((same_deriv a hy' ((atlas w).reg y trivial) hy.1).mp h₃).eq_of_nhds
  apply (germ v).symm.trans
  rw [← h]
  exact germ u

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
