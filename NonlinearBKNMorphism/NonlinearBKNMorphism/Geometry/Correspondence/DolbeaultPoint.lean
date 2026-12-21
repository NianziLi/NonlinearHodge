import NonlinearBKNMorphism.Geometry.Correspondence.PotentialDisks
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneLift

/-!
# The scalar Dolbeault equation in an arbitrary chart

A pointwise solution is a germ condition. A solution on a model disk
therefore determines the equation in intrinsic tangent coordinates.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy
open Vanishing.Scalar Coupling.Global Bochner
universe u
attribute [local instance] covectorReal covectorTower covectorManifold
  covectorMeasurable covectorBorel covectorSpace covectorBorelSpace

variable {Y : ComplexManifold.{u}}
local notation "E" => Y.model
local notation "X" => Y.carrier

local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)

def SolvesAt (α : X → E →L[ℝ] ℂ) (a : ℝ) (y : X) (f : X → ℂ) : Prop :=
  ContMDiffAt R 𝓘(ℝ,ℂ) ∞ f y ∧ barPart (D E ℂ f y) = a • α y

variable {α : Y.carrier → Y.model →L[ℝ] ℂ} {a : ℝ} {f : Y.carrier → ℂ} {y : Y.carrier}

theorem SolvesAt.congr {f' : X → ℂ} (he : f =ᶠ[𝓝 y] f') (h : SolvesAt (Y := Y) α a y f) :
    SolvesAt (Y := Y) α a y f' := by
  refine ⟨h.1.congr_of_eventuallyEq he.symm,?_⟩
  have heq := ((h.1.mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq_abuse
    he.symm).mfderiv
  unfold D
  rw [heq]
  exact h.2

theorem SolvesAt.of_model {p : X} (hy : y ∈ (chartAt E p).source)
    {b : E → ℂ} (hb : ContDiffAt ℝ ∞ b (chartAt E p y))
    (he : barPart (fderiv ℝ b (chartAt E p y)) =
      a • inParameter α (chartAt E p).symm (chartAt E p y)) :
    SolvesAt (Y := Y) α a y (b ∘ chartAt E p) := by
  let e := chartAt E p
  have hc := (contMDiffOn_chart (I := R) (x := p) (n := ∞)).contMDiffAt
    (e.open_source.mem_nhds hy)
  have hr := hc.mdifferentiableAt (by simp)
  have hi := (mdifferentiable_chart (I := R) p).symm.mdifferentiableAt (e.map_source hy)
  have hl : e.symm ∘ e =ᶠ[𝓝 y] id := e.eventually_left_inverse hy
  have hinv (w : E) : D E E e.symm (e y) (D E E e y w) = w := by
    have hd := (hi.hasMFDerivAt.comp y hr.hasMFDerivAt).congr_of_eventuallyEq_abuse hl.symm
    have hh := hd.mfderiv
    rw [mfderiv_id] at hh
    exact (DFunLike.congr_fun hh w).symm
  refine ⟨hb.contMDiffAt.comp y hc,?_⟩
  have hd := mfderiv_comp y (hb.contMDiffAt.mdifferentiableAt (by simp)) hr
  rw [mfderiv_eq_fderiv] at hd
  have hD : D E ℂ (b ∘ e) y = (fderiv ℝ b (e y)).comp (D E E e y) := hd
  rw [hD]
  apply ContinuousLinearMap.ext
  intro w
  have hw := DFunLike.congr_fun he (D E E e y w)
  have hI : D E E e y (Complex.I • w) = Complex.I • D E E e y w :=
    Subfibrations.complexJ_mfderiv ((mdifferentiable_chart (I := C) p).mdifferentiableAt hy) hr w
  change barPart (fderiv ℝ b (e y)) (D E E e y w) =
    (a • (α (e.symm (e y))).comp (D E E e.symm (e y))) (D E E e y w) at hw
  rw [smul_apply,ContinuousLinearMap.comp_apply,hinv,e.left_inv hy] at hw
  rw [barPart_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hI]
  exact (barPart_apply _ _).symm.trans hw

theorem SolvesAt.holomorphic (h : SolvesAt (Y := Y) α 0 y f) :
    MDifferentiableAt C 𝓘(ℂ,ℂ) f y := by
  refine ⟨h.1.continuousAt.continuousWithinAt,?_⟩
  have hr := h.1.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (f ∘ (chartAt E y).symm) (chartAt E y y) := by
    have ho := (mdifferentiable_chart (I := R) y).symm.mdifferentiableAt
      ((chartAt E y).map_source (mem_chart_source _ _))
    exact mdifferentiableAt_iff_differentiableAt.mp
      (hr.comp_of_eq _ ho ((chartAt E y).left_inv (mem_chart_source _ _)))
  suffices DifferentiableAt ℂ (f ∘ (chartAt E y).symm) (chartAt E y y) from
    this.differentiableWithinAt
  have hD : barPart (D E ℂ f y) = 0 := by
    apply h.2.trans
    ext w
    simp
  have hu : D E ℂ f y = fderiv ℝ (f ∘ (chartAt E y).symm) (chartAt E y y) := by
    unfold D mfderiv
    rw [ite_eq_left hr]
    change fderivWithin ℝ (f ∘ (chartAt E y).symm) (range (id : E → E)) _ = _
    rw [range_id,fderivWithin_univ]
    rfl
  rw [hu] at hD
  apply differentiableAt_complex_of_real hd
  intro w
  have hh := DFunLike.congr_fun hD (Complex.I • w)
  rw [barPart_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
    zero_apply] at hh
  change fderiv ℝ (f ∘ (chartAt E y).symm) (chartAt E y y) (Complex.I • w) =
    Complex.I * fderiv ℝ (f ∘ (chartAt E y).symm) (chartAt E y y) w
  linear_combination 2 * hh

end NonlinearBKNMorphism.ProjectiveMonodromy
