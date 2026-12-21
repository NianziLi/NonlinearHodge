import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.BaseHermitianForm
import NonlinearBKNMorphism.Cohomology.Transgression.ChartDescent

/-!
# From suspended Hermitian tensors to closed real two-forms

The Hermitian convention is linear in the second argument. Its imaginary
part is therefore positive on (v, iv). In a holomorphic parametrization,
the coefficients are the imaginary parts of the given complex coefficients.
Their cyclic differential identity is the exterior derivative equation.
The inverse charts then give both assertions on arbitrary real plots.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open Filter Set
open scoped Manifold ContDiff Topology

universe u

local instance suspendedReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance suspendedTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance suspendedManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

/-- The pointwise Hermitian pairing as a real bilinear map. -/
def metric (y : Y.carrier) : BaseHermitian Y.model where
  form := LinearMap.mk₂ ℝ (fun u v : Y.model => g.eval (y,u,v))
    (fun u v w => by
      rw [h.hermitian y (u+v) w, h.add, star_add, ← h.hermitian, ← h.hermitian])
    (fun r u v => by
      rw [h.hermitian y (r • u) v, ← Complex.coe_smul, h.smul, star_mul,
        ← h.hermitian, Complex.real_smul, Complex.star_def, Complex.conj_ofReal, mul_comm])
    (fun u v w => h.add y u v w)
    (fun r u v => by rw [← Complex.coe_smul, h.smul, Complex.real_smul])
  linear_I := fun u v => h.smul Complex.I y u v
  symm := h.hermitian y
  pos := h.positive y

def asTwoForm : Subfibrations.TwoForm Y.model Y.carrier :=
  BaseHermitian.asTwoForm h.metric

theorem form_apply (y : Y.carrier) (u v : Y.model) :
    val h.asTwoForm y ![u,v] = (g.eval (y,u,v)).im := rfl

local notation "IY" => 𝓘(ℂ,Y.model)
local notation "RY" => 𝓘(ℝ,Y.model)

/-- Real and complex tangent maps agree in the shared atlas. -/
private theorem real_derivative {φ : Y.model → Y.carrier} {x : Y.model}
    (hc : MDifferentiableAt IY IY φ x)
    (hr : MDifferentiableAt RY RY φ x) (u : Y.model) :
    D Y.model Y.model φ x u = (show Y.model from mfderiv IY IY φ x u) := by
  have h' := ((mdifferentiableAt_iff φ x).mp hc).2
  rw [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h'
  let k := (chartAt Y.model (φ x)) ∘ φ ∘ (chartAt Y.model x).symm
  have hk : DifferentiableAt ℂ k (chartAt Y.model x x) := h'
  unfold D mfderiv
  rw [ite_eq_left hr, ite_eq_left hc, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ k (chartAt Y.model x x) u = fderiv ℂ k (chartAt Y.model x x) u
  rw [(hk.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

/-- Pulling back the real form recovers the prescribed coordinate coefficients. -/
theorem plot_eq {φ : Y.model → Y.carrier} {x : Y.model}
    (hc : MDifferentiableAt IY IY φ x)
    (hr : MDifferentiableAt RY RY φ x) (u v : Y.model) :
    plot h.asTwoForm φ x ![u,v] = (coefficient Y g φ u v x).im := by
  rw [plot_eval, form_apply, real_derivative hc hr, real_derivative hc hr]
  rfl

private theorem cyclic_extDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V}
    (hd : DifferentiableAt ℝ A x)
    (hc : ∀ u v w : V, fderiv ℝ (fun z => A z ![v,w]) x u +
      fderiv ℝ (fun z => A z ![w,u]) x v + fderiv ℝ (fun z => A z ![u,v]) x w = 0) :
    extDeriv A x = 0 := by
  ext a
  have h₀ : (0 : Fin 3).removeNth a = ![a 1,a 2] := by
    funext j
    fin_cases j <;> rfl
  have h₁ : (1 : Fin 3).removeNth a = ![a 0,a 2] := by
    funext j
    fin_cases j <;> rfl
  have h₂ : (2 : Fin 3).removeNth a = ![a 0,a 1] := by
    funext j
    fin_cases j <;> rfl
  have he : (fun z => A z ![a 0,a 2]) = -(fun z => A z ![a 2,a 0]) :=
    funext fun z => Coupling.swap_two (A z) _ _
  rw [extDeriv_apply hd, Fin.sum_univ_three, h₀, h₁, h₂, he, fderiv_neg]
  simpa using hc (a 0) (a 1) (a 2)

/-- The form is smooth and closed in every holomorphic parametrization. -/
theorem plot_regular {U : Set Y.model} (ho : IsOpen U) (φ : Y.model → Y.carrier)
    (hφ : MDifferentiableOn IY IY φ U) :
    ContDiffOn ℝ ∞ (plot h.asTwoForm φ) U ∧
      ∀ x ∈ U, extDeriv (plot h.asTwoForm φ) x = 0 := by
  have hr : ContMDiffOn RY RY ∞ φ U :=
    Subfibrations.smoothOn_of_complex ho (Subfibrations.holomorphic_smoothOn ho hφ)
  have eq {x : Y.model} (hx : x ∈ U) (u v : Y.model) :
      (fun z => plot h.asTwoForm φ z ![u,v]) =ᶠ[𝓝 x]
        fun z => (coefficient Y g φ u v z).im := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact h.plot_eq ((hφ z hz).mdifferentiableAt (ho.mem_nhds hz))
      ((hr.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp)) _ _
  have hs (x : Y.model) (hx : x ∈ U) : ContDiffAt ℝ ∞ (plot h.asTwoForm φ) x := by
    apply contDiffAt_of_exterior_eval
    intro a
    have ha : a = ![a 0,a 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    exact (Complex.imCLM.contDiff.contDiffAt.comp x
      ((h.smooth ho φ hφ (a 0) (a 1)).contDiffAt (ho.mem_nhds hx))).congr_of_eventuallyEq
        (eq hx _ _)
  refine ⟨fun x hx => (hs x hx).contDiffWithinAt,?_⟩
  intro x hx
  apply cyclic_extDeriv ((hs x hx).differentiableAt (by simp))
  intro u v w
  rw [(eq hx v w).fderiv_eq, (eq hx w u).fderiv_eq, (eq hx u v).fderiv_eq]
  exact h.closed ho φ hφ x hx u v w

private theorem chart_regular (y : Y.carrier) :
    ContDiffOn ℝ ∞ (plot h.asTwoForm (chartAt Y.model y).symm) (chartAt Y.model y).target ∧
      ∀ x ∈ (chartAt Y.model y).target,
        extDeriv (plot h.asTwoForm (chartAt Y.model y).symm) x = 0 :=
  h.plot_regular (chartAt Y.model y).open_target _
    ((contMDiffOn_chart_symm (I := IY) (x := y) (n := ∞)).mdifferentiableOn (by simp))

theorem smoothTwo : Subfibrations.SmoothTwo h.asTwoForm :=
  smoothTwo_of_charts (chartAt Y.model) (fun _ => mem_chart_source _ _)
    (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm)
    (fun y => (h.chart_regular y).1)

theorem closedTwo : Subfibrations.ClosedTwo h.asTwoForm :=
  closedTwo_of_charts (chartAt Y.model) (fun _ => mem_chart_source _ _)
    (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm)
    (fun y => (h.chart_regular y).1) (fun y => (h.chart_regular y).2)

theorem hermitian_form :
    Subfibrations.Hermitian (baseComplex Y.model Y.carrier) h.asTwoForm :=
  ⟨h.smoothTwo, BaseHermitian.form_type h.metric,
    fun z hz => BaseHermitian.form_positive h.metric z.1 z.2 hz⟩

include h in
theorem exists_closedHermitian :
    ∃ η : Subfibrations.TwoForm Y.model Y.carrier,
      Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η ∧
      Subfibrations.ClosedTwo η :=
  ⟨h.asTwoForm, h.hermitian_form, h.closedTwo⟩

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

namespace NzLean.NonlinearHarmonicMetrics.Definition520.KahlerBase

/-- The Kähler tensor in the base object supplies a closed Hermitian
form for the real differential-geometric constructions. -/
theorem exists_closedHermitian (K : KahlerBase.{u}) :
    ∃ η : Subfibrations.TwoForm K.S.model K.S.carrier,
      Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) η ∧
      Subfibrations.ClosedTwo η := by
  obtain ⟨_,h⟩ := K.kahler
  exact h.exists_closedHermitian

end NzLean.NonlinearHarmonicMetrics.Definition520.KahlerBase
