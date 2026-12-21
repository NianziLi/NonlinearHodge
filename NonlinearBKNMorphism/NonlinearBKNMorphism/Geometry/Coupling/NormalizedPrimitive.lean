import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Normalization on one fiber

For a preconnected real manifold and any nonzero finite measure, an
integrable primitive is unique after its mean is fixed. This gives a
linear choice on any linear family of exact one-forms, including the
one-forms obtained by contraction with Hamiltonian vector fields.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open MeasureTheory Filter Set
open scoped Manifold Topology ContDiff

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Y] [ChartedSpace V Y]

theorem locallyConstant_of_zero_differential [IsManifold 𝓘(ℝ,V) 1 Y]
    {F : Y → ℝ} (hd : MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F)
    (hz : ∀ y, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F y = 0) : IsLocallyConstant F := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source _ _
  have he (z : V) (h : z ∈ e.target) :
      HasFDerivAt (F ∘ e.symm) (0 : V →L[ℝ] ℝ) z := by
    have hg : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.symm z :=
      (mdifferentiable_chart _).symm.mdifferentiableAt h
    have hh := (hd (e.symm z)).hasMFDerivAt.comp z hg.hasMFDerivAt
    rw [hz, ContinuousLinearMap.zero_comp] at hh
    exact hh.hasFDerivAt
  have ho := e.open_target.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun z h => (he z h).differentiableAt.differentiableWithinAt)
    (fun z h => (he z h).fderiv) {F y}
  have hm : e y ∈ e.target ∩ (F ∘ e.symm) ⁻¹' {F y} := by
    refine ⟨e.map_source hy, ?_⟩
    change F (e.symm (e y)) = F y
    rw [e.left_inv hy]
  filter_upwards [e.open_source.mem_nhds hy, (e.continuousAt hy).eventually
    (ho.eventually_mem hm)] with z hz hw
  have h : F (e.symm (e z)) = F y := hw.2
  rwa [e.left_inv hz] at h

variable [MeasurableSpace Y]

def normalizePrimitive (μ : Measure Y) (F : Y → ℝ) (y : Y) : ℝ :=
  F y - ⨍ z, F z ∂μ

/-- An integrable primitive whose integral is zero. -/
structure IsNormalizedPrimitive (μ : Measure Y) (η : Y → V →L[ℝ] ℝ) (F : Y → ℝ) : Prop where
  differentiable : MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F
  differential : ∀ y, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F y = η y
  integrable : Integrable F μ
  zero : ∫ y, F y ∂μ = 0

variable {μ : Measure Y} {η θ : Y → V →L[ℝ] ℝ} {F G : Y → ℝ}

theorem isNormalizedPrimitive_normalize [IsFiniteMeasure μ]
    (hd : MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F) (hi : Integrable F μ)
    (he : ∀ y, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F y = η y) :
    IsNormalizedPrimitive μ η (normalizePrimitive μ F) := by
  let c := ⨍ z, F z ∂μ
  refine ⟨hd.sub (mdifferentiable_const (c := c)), ?_, hi.sub (integrable_const c),
    integral_sub_average μ F⟩
  intro y
  have h := mfderiv_sub (hd y) (mdifferentiableAt_const (c := c))
  erw [mfderiv_const, sub_zero] at h
  exact h.trans (he y)

namespace IsNormalizedPrimitive

theorem add (hF : IsNormalizedPrimitive μ η F) (hG : IsNormalizedPrimitive μ θ G) :
    IsNormalizedPrimitive μ (η + θ) (F + G) := by
  refine ⟨hF.differentiable.add hG.differentiable, ?_, hF.integrable.add hG.integrable, ?_⟩
  · intro y
    rw [mfderiv_add (hF.differentiable y) (hG.differentiable y), hF.differential, hG.differential]
    rfl
  · exact (integral_add hF.integrable hG.integrable).trans (by rw [hF.zero, hG.zero, add_zero])

theorem smul (hF : IsNormalizedPrimitive μ η F) (r : ℝ) :
    IsNormalizedPrimitive μ (r • η) (r • F) := by
  refine ⟨hF.differentiable.const_smul r, ?_, hF.integrable.smul r, ?_⟩
  · intro y
    rw [const_smul_mfderiv (hF.differentiable y), hF.differential]
    rfl
  · exact (integral_smul r F).trans (by rw [hF.zero, smul_zero])

theorem unique [IsFiniteMeasure μ] [NeZero μ] [IsManifold 𝓘(ℝ,V) 1 Y] [PreconnectedSpace Y]
    (hF : IsNormalizedPrimitive μ η F) (hG : IsNormalizedPrimitive μ η G) : F = G := by
  have h := locallyConstant_of_zero_differential (hF.differentiable.sub hG.differentiable)
    (fun y => by
      rw [mfderiv_sub (hF.differentiable y) (hG.differentiable y), hF.differential,
        hG.differential]
      exact sub_self (η y))
  funext y
  have he : (F - G) = fun _ => F y - G y :=
    funext fun z => h.apply_eq_of_preconnectedSpace z y
  have hz : ∫ z, (F - G) z ∂μ = 0 :=
    (integral_sub hF.integrable hG.integrable).trans (by rw [hF.zero, hG.zero, sub_self])
  have ha : ⨍ z, (F - G) z ∂μ = 0 := by rw [average_eq, hz, smul_zero]
  rw [he, average_const] at ha
  exact sub_eq_zero.mp ha

end IsNormalizedPrimitive

variable (μ : Measure Y) [IsFiniteMeasure μ] [NeZero μ]
    [IsManifold 𝓘(ℝ,V) 1 Y] [PreconnectedSpace Y]

theorem existsUnique_normalizedPrimitive (η : Y → V →L[ℝ] ℝ)
    (h : ∃ F : Y → ℝ, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F ∧ Integrable F μ ∧
      ∀ y, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F y = η y) :
    ∃! F, IsNormalizedPrimitive μ η F := by
  obtain ⟨F, hd, hi, he⟩ := h
  have hn := isNormalizedPrimitive_normalize hd hi he
  exact ⟨_, hn, fun _ hG => hG.unique hn⟩

/-- Pointwise existence suffices to construct a unique linear family. -/
theorem existsUnique_linearPrimitive {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (L : A →ₗ[ℝ] Y → V →L[ℝ] ℝ)
    (h : ∀ a, ∃ F : Y → ℝ, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F ∧ Integrable F μ ∧
      ∀ y, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) F y = L a y) :
    ∃! m : A →ₗ[ℝ] (Y → ℝ), ∀ a, IsNormalizedPrimitive μ (L a) (m a) := by
  choose g hg using fun a => (existsUnique_normalizedPrimitive μ (L a) (h a)).exists
  let m : A →ₗ[ℝ] (Y → ℝ) :=
    { toFun := g
      map_add' := fun a b => (hg _).unique (by rw [map_add]; exact (hg a).add (hg b))
      map_smul' := fun r a => (hg _).unique (by
        rw [map_smul, RingHom.id_apply]
        exact (hg a).smul r) }
  exact ⟨m, hg, fun _ hn => LinearMap.ext fun a => (hn a).unique (hg a)⟩

end NonlinearBKNMorphism.Coupling
