import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic

/-!
# Realizing a complex atlas as a complex manifold

The transition maps of charts intertwining the same endomorphism are
analytic. The identity on the underlying space has real derivative
equal to the derivative of the preferred chart.
-/

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates.Cover

universe u
variable {D X E : Type u}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] [ChartedSpace D X] [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {I : X → D →ₗ[ℝ] D} (C : Cover I E)

omit [T2Space X] [SecondCountableTopology X] in
theorem analytic : letI := C.charts
    IsManifold 𝓘(ℂ,E) ω X := by
  let _ := C.charts
  let _ := FiniteDimensional.completeSpace ℂ E
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  let a := C.atPoint x
  let b := C.atPoint y
  have ho := (a.e.symm.trans b.e).open_source
  have hd := (a.transition b).differentiableOn one_ne_zero
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,range_id,inter_univ]
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd ho hd).contDiffOn ho.uniqueDiffOn

def realized : ComplexManifold.{u} where
  carrier := X
  model := E
  charted := C.charts
  smoothAtlas := C.analytic

def identify : X ≃ C.realized.carrier := Equiv.refl X

local notation "IR" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,C.realized.model)

theorem identify_mdifferentiable : MDifferentiable IR IE C.identify := by
  intro x
  have hx := ((C.atPoint x).forward x (C.mem x)).mdifferentiableAt one_ne_zero
  refine (mdifferentiableAt_iff _ _).mpr ⟨continuousAt_id, ?_⟩
  exact hx.differentiableWithinAt_writtenInExtChartAt

theorem inverse_mdifferentiable : MDifferentiable IE IR C.identify.symm := by
  intro x
  let y : X := C.identify.symm x
  let a := C.atPoint y
  have hx := (a.inverse _ (a.e.map_source (C.mem y))).mdifferentiableAt one_ne_zero
  refine (mdifferentiableAt_iff _ _).mpr ⟨continuousAt_id, ?_⟩
  have h := hx.differentiableWithinAt_writtenInExtChartAt
  change DifferentiableWithinAt ℝ ((chartAt D (a.e.symm (a.e y))) ∘ a.e.symm)
    (range (id : E → E)) (a.e y) at h
  rw [a.e.left_inv (C.mem y)] at h
  exact h

theorem identify_derivative (x : X) (v : D) :
    realD D C.realized.model C.identify x v =
      realD D E (C.atPoint x).e x v := by
  unfold realD mfderiv
  rw [ite_eq_left (C.identify_mdifferentiable x),
    ite_eq_left (((C.atPoint x).forward x (C.mem x)).mdifferentiableAt one_ne_zero)]
  rfl

theorem identify_complex (x : X) (v : D) :
    realD D C.realized.model C.identify x (I x v) =
      Complex.I • realD D C.realized.model C.identify x v := by
  rw [C.identify_derivative,C.identify_derivative]
  exact (C.atPoint x).cr x (C.mem x) v

section Restriction

variable {A B M N : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace M] [ChartedSpace A M] [TopologicalSpace N] [ChartedSpace B N]
    {f : M → N} {x : M}

/-- Real restriction of the differential, in the same charts. -/
theorem restrict_derivative (h : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) f x) :
    MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) f x ∧
    ∀ v : A, (mfderiv 𝓘(ℂ,A) 𝓘(ℂ,B) f x v : B) = realD A B f x v := by
  let p := chartAt A x x
  let g := chartAt B (f x) ∘ f ∘ (chartAt A x).symm
  have hg : DifferentiableWithinAt ℂ g (range (id : A → A)) p :=
    h.differentiableWithinAt_writtenInExtChartAt
  rw [range_id,differentiableWithinAt_univ] at hg
  have hr : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) f x := by
    refine (mdifferentiableAt_iff _ _).mpr ⟨h.continuousAt, ?_⟩
    exact (hg.restrictScalars ℝ).differentiableWithinAt
  refine ⟨hr,fun v => ?_⟩
  unfold realD mfderiv
  rw [ite_eq_left hr,ite_eq_left h]
  change fderivWithin ℂ g (range (id : A → A)) p v =
    fderivWithin ℝ g (range (id : A → A)) p v
  rw [range_id,fderivWithin_univ,fderivWithin_univ,(hg.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

end Restriction

local notation "IC" => 𝓘(ℂ,C.realized.model)

/-- The complex coordinate of a transported vector is the real
coordinate of the original vector, in every overlapping chart. -/
theorem chart_identify (i x : X) (hx : x ∈ (C.atPoint i).e.source) (v : D) :
    (mfderiv IC IC (chartAt C.realized.model (C.identify i)) (C.identify x)
      (realD D C.realized.model C.identify x v) : C.realized.model) =
        realD D E (C.atPoint i).e x v := by
  have hc : MDifferentiableAt IC IC (chartAt C.realized.model (C.identify i)) (C.identify x) :=
    (mdifferentiable_chart (I := IC) (C.identify i)).mdifferentiableAt hx
  rw [(restrict_derivative hc).2]
  exact DFunLike.congr_fun (realD_comp x (restrict_derivative hc).1
    (C.identify_mdifferentiable x)).symm v

end NonlinearBKNMorphism.Graphs.ComplexCoordinates.Cover
