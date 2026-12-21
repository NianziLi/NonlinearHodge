import NonlinearBKNMorphism.Cohomology.Sections.ExactForms
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyHorizontal
import NonlinearBKNMorphism.Geometry.Correspondence.PrimitiveUniqueness
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
Poincaré's lemma for real covector fields on a smooth manifold. Closure
is symmetry of the derivative of the pulled-back one-form, equivalently
vanishing of its actual exterior derivative. Local primitives are obtained
by integration on convex balls in preferred charts.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.Primitive

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]

open Bochner Coupling.Global

/-- Smoothness and closedness in the preferred real coordinates. -/
def ClosedOne (η : X → E →L[ℝ] ℝ) : Prop :=
  ∀ i z, z ∈ (chartAt E i).target →
    ContDiffAt ℝ ∞ (plotOne η (chartAt E i).symm) z ∧
    ∀ v w, fderiv ℝ (plotOne η (chartAt E i).symm) z v w =
      fderiv ℝ (plotOne η (chartAt E i).symm) z w v

variable {η : X → E →L[ℝ] ℝ}

theorem ClosedOne.of_extDeriv
    (hs : ∀ i z, z ∈ (chartAt E i).target →
      ContDiffAt ℝ ∞ (plotOne η (chartAt E i).symm) z)
    (hc : ∀ i z, z ∈ (chartAt E i).target →
      extDeriv (asOne ∘ plotOne η (chartAt E i).symm) z = 0) :
    ClosedOne η := by
  intro i z hz
  refine ⟨hs i z hz,fun v w => sub_eq_zero.mp ?_⟩
  rw [← extDeriv_asOne ((hs i z hz).differentiableAt (by simp)),hc i z hz]
  rfl

/-- Local smooth primitives with a common differential. -/
def Potential.Represents (a : Potential X) (η : X → E →L[ℝ] ℝ) : Prop :=
  ∀ i y, y ∈ a.U i → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (a.g i) y ∧
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (a.g i) y (η y)

variable [IsManifold 𝓘(ℝ,E) ∞ X]

private theorem chart_comp {i y : X} (hy : y ∈ (chartAt E i).source) {φ : E → ℝ}
    (hp : HasFDerivAt φ (plotOne η (chartAt E i).symm (chartAt E i y)) (chartAt E i y)) :
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (φ ∘ chartAt E i) y (η y) := by
  let e := chartAt E i
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e y := (mdifferentiable_chart _).mdifferentiableAt hy
  have hi : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e y) :=
    (mdifferentiable_chart _).symm.mdifferentiableAt (e.map_source hy)
  have hh : e.symm ∘ e =ᶠ[𝓝 y] id :=
    (e.open_source.eventually_mem hy).mono fun _ hz => e.left_inv hz
  have hc : (D E E e.symm (e y)).comp (D E E e y) = ContinuousLinearMap.id ℝ E := by
    have h := hh.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp y hi hd,mfderiv_id] at h
    exact h
  have he : (plotOne η e.symm (e y)).comp (D E E e y) = η y := by
    rw [plotOne,e.left_inv hy,ContinuousLinearMap.comp_assoc,hc,ContinuousLinearMap.comp_id]
  rw [← he]
  exact hp.hasMFDerivAt.comp y hd.hasMFDerivAt

/-- Poincaré's lemma on a neighborhood of a prescribed point. -/
theorem ClosedOne.local_primitive (hη : ClosedOne η) (i : X) :
    ∃ (U : Set X) (g : X → ℝ), IsOpen U ∧ i ∈ U ∧
      ∀ y ∈ U, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g y ∧
        HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) g y (η y) := by
  let e := chartAt E i
  let coeff := plotOne η e.symm
  have hi : i ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hi))
  let B := Metric.ball (e i) r
  have hB : IsOpen B := Metric.isOpen_ball
  have hw : ContDiffOn ℝ ∞ coeff B := fun z hz => (hη i z (hs hz)).1.contDiffWithinAt
  obtain ⟨φ,hφ⟩ := (convex_ball (e i) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    hB (hw.differentiableOn (by simp)) (fun z hz => (hη i z (hs hz)).2)
  have hp : ContDiffOn ℝ ∞ φ B := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen hB]
    exact ⟨fun z hz => (hφ z hz).differentiableAt.differentiableWithinAt,
      hw.congr (fun z hz => (hφ z hz).fderiv)⟩
  refine ⟨e.source ∩ e ⁻¹' B,φ ∘ e,e.isOpen_inter_preimage hB,⟨hi,Metric.mem_ball_self hr⟩,
    fun y hy => ⟨?_,chart_comp hy.1 (hφ (e y) hy.2)⟩⟩
  exact (hp.contDiffAt (hB.mem_nhds hy.2)).comp_contMDiffAt
    (contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy.1))

/-- Local integration gives a potential atlas, with locally constant
differences on every overlap, including disconnected ones. -/
theorem ClosedOne.potential (hη : ClosedOne η) : ∃ a : Potential X, a.Represents η := by
  choose U g ho hm hd using hη.local_primitive
  refine ⟨⟨U,ho,hm,g,?_⟩,hd⟩
  intro i j x hi hj
  change ∀ᶠ y in 𝓝 x, (g i - g j) y = (g i - g j) x
  apply Graphs.Suspension.constant_at_zero (J := 𝓘(ℝ,E))
  filter_upwards [(ho i).eventually_mem hi,(ho j).eventually_mem hj] with y hy hz
  have hw := (hd i y hy).2.sub (hd j y hz).2
  erw [sub_self (η y)] at hw
  exact hw

end NonlinearBKNMorphism.Primitive
