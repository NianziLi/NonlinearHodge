import NonlinearBKNMorphism.Geometry.Coupling.FiberMean

/-!
# A compact fiber measured in real coordinates

A compatible almost complex structure fixes the volume of the
symplectic form. No complex chart on the parameter manifold is used.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MeasureTheory Set Graphs.Hamiltonian
open scoped Manifold ContDiff

variable {A B X S : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

structure SymplecticSlice (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    (f : X → S) (s : S) (W : Subfibrations.TwoForm A X) where
  e : Y ≃ {x // f x = s}
  smooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ (fun y => (e y).val)
  metric : MetricTensor V Y
  J : Y → V →ₗ[ℝ] V
  square : ∀ y v, J y (J y v) = -v
  compatible : ∀ y v w, metric.form y (J y v) w =
    val (Subfibrations.pullTwo V (fun y => (e y).val) W) y ![v,w]

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Y] [ChartedSpace V Y]

namespace SymplecticSlice

variable [IsManifold 𝓘(ℝ,V) ∞ Y] (F : SymplecticSlice V Y f s W)

def incl (y : Y) : X := (F.e y).val

omit [TopologicalSpace S] in
theorem projects (y : Y) : f (F.incl y) = s := (F.e y).property

def omega : Subfibrations.TwoForm V Y := Subfibrations.pullTwo V F.incl W

theorem vertical (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f) (y : Y) (z : V) :
    D A B f (F.incl y) (D V A F.incl y z) = 0 := by
  have he : f ∘ F.incl = fun _ => s := funext F.projects
  have d := mfderiv_comp y ((hf (F.incl y)).mdifferentiableAt (by simp))
    (show MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) F.incl y from
      (F.smooth y).mdifferentiableAt (by simp))
  rw [he, mfderiv_const] at d
  exact (DFunLike.congr_fun d z).symm

omit [TopologicalSpace S] in
theorem immersion (y : Y) : Function.Injective (D V A F.incl y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have h := F.metric.pos y v hn
  have e := F.compatible y (F.J y v) v
  change F.metric.form y (F.J y (F.J y v)) v =
    val (Subfibrations.pullTwo V F.incl W) y ![F.J y v,v] at e
  rw [F.square, map_neg, LinearMap.neg_apply, val_pull, hv,
    (val W _).map_coord_zero 1 (by rfl), neg_eq_zero] at e
  exact h.ne' e

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

def measure : Measure Y := F.metric.volume (Module.finBasis ℝ V) (Module.finrank ℝ V / 2)

def volume : ℝ := F.measure.real univ

omit [TopologicalSpace S] in
theorem finite [CompactSpace Y] : IsFiniteMeasure F.measure := by
  unfold measure
  have := F.metric.locallyFinite (Module.finBasis ℝ V) (Module.finrank ℝ V / 2)
  infer_instance

omit [TopologicalSpace S] in
theorem volume_pos [CompactSpace Y] [Nonempty Y] : 0 < F.volume := by
  have := F.finite
  have : F.measure.IsOpenPosMeasure := F.metric.openPos _ _
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos F.measure univ_nonempty).ne' (measure_ne_top _ _)

end SymplecticSlice

namespace FiberSlice

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,V) 1 Y] (F : FiberSlice V Y f s W)

local instance sliceBridgeSmooth : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance sliceBridgeRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

def toSymplecticSlice : SymplecticSlice V Y f s W where
  e := F.e
  smooth := F.smooth
  metric := baseMetric F.omega F.positive
  J _ := (Complex.I • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℝ
  square _ v := by
    change Complex.I • (Complex.I • v) = -v
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  compatible := baseMetric_form F.omega F.positive

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

omit [TopologicalSpace S] in
theorem toSymplecticSlice_measure : F.toSymplecticSlice.measure = F.measure := by
  have he : Module.finrank ℝ V / 2 = Module.finrank ℂ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
    omega
  rw [SymplecticSlice.measure, he, F.metric_measure]
  rfl

omit [TopologicalSpace S] in
theorem toSymplecticSlice_volume : F.toSymplecticSlice.volume = F.volume :=
  congrArg (fun μ : Measure Y => μ.real univ) F.toSymplecticSlice_measure

end FiberSlice
end NonlinearBKNMorphism.Coupling.Global
