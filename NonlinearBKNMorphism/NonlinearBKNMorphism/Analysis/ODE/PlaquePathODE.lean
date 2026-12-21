import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueSections
import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold

/-! # An ODE lift is a horizontal path in the plaque topology -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology unitInterval ContDiff

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)
  (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)

local instance plaqueRealX : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
local instance plaqueRealB : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
local instance plaqueRealZ : NormedSpace ℝ Z.model := NormedSpace.restrictScalars ℝ ℂ Z.model

local instance plaqueFiniteBaseTangent (b : B.carrier) :
    FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B.model) b) :=
  inferInstanceAs (FiniteDimensional ℂ B.model)

private theorem restrictHasMFDeriv {g : X.carrier → Z.carrier} {x : X.carrier}
    {L : X.model →L[ℂ] Z.model}
    (h : HasMFDerivAt 𝓘(ℂ,X.model) 𝓘(ℂ,Z.model) g x L) :
    HasMFDerivAt 𝓘(ℝ,X.model) 𝓘(ℝ,Z.model) g x (L.restrictScalars ℝ) :=
  ⟨h.1,h.2.restrictScalars ℝ⟩

/-- An actual real horizontal derivative implies locally constant vertical
labels on the whole closed interval, including at its endpoints. -/
theorem horizontal_of_ode (hs : P.HorizontalFor split)
    (c : ℝ → X.carrier) (v : ℝ → ℝ →L[ℝ] B.model)
    (ode : ∀ t ∈ unitInterval,
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X.model) c unitInterval t
        (((split (c t)).val.toContinuousLinearMap.restrictScalars ℝ).comp (v t))) :
    P.Horizontal (fun t : I => c t.val) := by
  letI : IsManifold 𝓘(ℝ,X.model) ∞ X.carrier := Submersion.underlyingRealManifold
  letI : IsManifold 𝓘(ℝ,Z.model) ∞ Z.carrier := Submersion.underlyingRealManifold
  have hc : ContinuousOn c unitInterval := fun t ht => (ode t ht).1
  intro i t ht
  let l (x : X.carrier) := (P.chart i x).2
  let e := chartAt Z.model (l (c t.val))
  have source : l (c t.val) ∈ e.source := mem_chart_source _ _
  have hlocal : ∀ᶠ r in 𝓝[unitInterval] t.val,
      c r ∈ (P.chart i).source ∧ l (c r) ∈ e.source := by
    have a : ∀ᶠ r in 𝓝[unitInterval] t.val, c r ∈ (P.chart i).source :=
      hc t.val t.property ((P.chart i).open_source.mem_nhds ht)
    have b : ∀ᶠ r in 𝓝[unitInterval] t.val, l (c r) ∈ e.source :=
      ((P.label_mdiff ht).continuousAt.comp_continuousWithinAt (hc t.val t.property))
        (e.open_source.mem_nhds source)
    exact a.and b
  obtain ⟨ε,hε,near⟩ :=
    Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlocal)
  let D : Set ℝ := unitInterval ∩ Metric.ball t.val ε
  have hcD : Convex ℝ D := (convex_Icc _ _).inter (convex_ball _ _)
  have sub (r : ℝ) (hr : r ∈ D) : c r ∈ (P.chart i).source ∧ l (c r) ∈ e.source :=
    near hr.2 hr.1
  have dz (r : ℝ) (hr : r ∈ D) :
      HasFDerivWithinAt (e ∘ l ∘ c) (0 : ℝ →L[ℝ] Z.model) D r := by
    have dl := restrictHasMFDeriv (P.label_mdiff (sub r hr).1).hasMFDerivAt
    have le := dl.comp_hasMFDerivWithinAt r (ode r hr.1)
    have zero : ((mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,Z.model) l (c r)).restrictScalars ℝ).comp
         (((split (c r)).val.toContinuousLinearMap.restrictScalars ℝ).comp (v r)) = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      exact P.label_kills_horizontal split hs (sub r hr).1 (v r w)
    erw [zero] at le
    have de : MDifferentiableAt 𝓘(ℝ,Z.model) 𝓘(ℝ,Z.model) e (l (c r)) :=
      (mdifferentiable_chart _).mdifferentiableAt (sub r hr).2
    have dh := de.hasMFDerivAt.comp_hasMFDerivWithinAt r le
    erw [ContinuousLinearMap.comp_zero] at dh
    exact (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp dh).mono inter_subset_left
  have htD : t.val ∈ D := ⟨t.property,Metric.mem_ball_self hε⟩
  have en : ∀ᶠ r : I in 𝓝 t, r.val ∈ Metric.ball t.val ε :=
    continuous_subtype_val.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  filter_upwards [en] with r hr
  have hrD : r.val ∈ D := ⟨r.property,hr⟩
  have bound := hcD.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    dz (fun _ _ => by simp) htD hrD
  have eq : e (l (c r.val)) = e (l (c t.val)) := by
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by simpa only [zero_mul, Function.comp_apply] using bound)
  exact e.injOn (sub r.val hrD).2 source eq

/-- Convert a solution of the actual connection ODE into the path-lifting
interface used by the holomorphic product construction. -/
def pathLift_of_ode (hs : P.HorizontalFor split) (γ : C(I,B.carrier)) (x : X.carrier)
    (c : ℝ → X.carrier) (init : c 0 = x)
    (over : ∀ t : I, f (c t.val) = γ t)
    (v : ℝ → ℝ →L[ℝ] B.model)
    (ode : ∀ t ∈ unitInterval,
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X.model) c unitInterval t
        (((split (c t)).val.toContinuousLinearMap.restrictScalars ℝ).comp (v t))) : P.PathLift γ x where
  curve := ⟨_,continuousOn_iff_continuous_domRestrict.mp (fun t ht => (ode t ht).1)⟩
  horizontal := P.horizontal_of_ode split hs c v ode
  projects := funext over
  start := init

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
