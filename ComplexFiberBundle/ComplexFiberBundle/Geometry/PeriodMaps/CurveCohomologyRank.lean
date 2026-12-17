import ComplexFiberBundle.Geometry.PeriodMaps.FiniteCohomologyRank
import ComplexFiberBundle.Geometry.PeriodMaps.CurveKahlerMetric
import ComplexFiberBundle.Geometry.PeriodMaps.SmoothProjectiveFamilyCharts
import ComplexFiberBundle.Geometry.ComplexBundles.SubmersionFibers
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


theorem form_surjective : Function.Surjective (form (C := C)) := by
  intro w
  have h : ∃ p : Atlas C, ∀ x (a : CurveChart x) z,
      z ∈ a.c.source → w.coeff x a z = a.deriv (p.code.rep z) z := by
    let _ : IsManifold 𝓘(ℂ, Coord 1) 1 C := IsManifold.of_le (n := ∞) (by simp)
    have hf : ContMDiff 𝓘(ℂ, Coord 1) 𝓘(ℂ, Coord 0) ⊤ (pointMap C) := contMDiff_const
    unfold Atlas
    rw [basic_point]
    obtain ⟨r,hr⟩ := dRel_surjective hf
      (fun _ _ => ⟨0,@Subsingleton.elim (Coord 0) _ _ _⟩) (by simp [Coord]) ⊤ w
    obtain ⟨p,rfl⟩ := Quotient.exists_rep r
    rw [← hr]
    exact ⟨p,fun _ a _ hz => differentiated_apply p a trivial hz⟩
  obtain ⟨p,hp⟩ := h
  have h0 : cls _ p.code ∈ FormsKer C :=
    LinearMap.mem_ker.mpr ((LocalPrimitives.map_delta (complexToOx 1 C)
      (LocalPrimitives.form p)).trans (cls_zero _))
  refine ⟨⟨_,h0⟩,Omega.ext ?_⟩
  intro x a z _ hz
  exact (form_independent _ p rfl x a z hz).trans (hp x a z hz).symm

def differentialEquiv : CurveDifferentials C ≃ FormsKer C :=
  (Equiv.ofBijective form ⟨form_injective,form_surjective⟩).symm

instance : AddCommGroup (CurveDifferentials C) := differentialEquiv.addCommGroup
instance : Module ℂ (CurveDifferentials C) := AddEquiv.module _ differentialEquiv.addEquiv

def holomorphicPeriods : CurveDifferentials C ≃ₗ[ℂ] FormsKer C :=
  AddEquiv.linearEquiv ℂ (differentialEquiv (C := C)).addEquiv

def differentialValue (x : C) (a : CurveChart x) (z : C) (hz : z ∈ a.c.source) :
    CurveDifferentials C →ₗ[ℂ] ℂ :=
  (coeffLinear x a z hz).comp holomorphicPeriods.toLinearMap

theorem differentialValue_apply (x : C) (a : CurveChart x) (z : C) (hz : z ∈ a.c.source)
    (w : CurveDifferentials C) : differentialValue x a z hz w = w.coeff x a z := by
  change (differentialEquiv.symm (differentialEquiv w)).coeff x a z = w.coeff x a z
  rw [Equiv.symm_apply_apply]

variable [T2Space C]

theorem curve_cohomology :
    FiniteDimensional ℂ (CurveDifferentials C) ∧ FiniteDimensional ℂ (TopOne C) ∧
    FiniteDimensional ℂ (HolOne 1 C) ∧ Function.Surjective (projection 1 C) ∧
    Module.finrank ℂ (TopOne C) = 2 * Module.finrank ℂ (HolOne 1 C) ∧
    Module.finrank ℂ (CurveDifferentials C) = Module.finrank ℂ (HolOne 1 C) := by
  let _ : MeasurableSpace C := borel C
  let _ : BorelSpace C := ⟨rfl⟩
  obtain ⟨om,hom⟩ := curve_kahler C
  let _ : FiniteDimensional ℂ (FormsKer C) := finite_kernel
  let _ := finite_hol hom
  let e : FormsKer C ≃ₗ[ℂ] HolOne 1 C :=
    (conjugateKernel hom).trans (conjugateBasis (HolOne 1 C))
  exact ⟨holomorphicPeriods.symm.finiteDimensional,finite_top hom,finite_hol hom,
    complex_surjective hom,twice_hol hom,
    holomorphicPeriods.finrank_eq.trans e.finrank_eq⟩

theorem homeomorphic_rank {D : Type} [TopologicalSpace D] [ChartedSpace (Coord 1) D]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ D] [CompactSpace D] [T2Space D] (e : C ≃ₜ D) :
    Module.finrank ℂ (HolOne 1 C) = Module.finrank ℂ (HolOne 1 D) := by
  have h := (transport e).finrank_eq
  rw [(curve_cohomology (C := C)).2.2.2.2.1,(curve_cohomology (C := D)).2.2.2.2.1] at h
  omega

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.Submersion

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}

def fiberTransport {s t : S} (b : FamilyChart f s (CurveFiber f s)) (ht : t ∈ b.U) :
    CurveFiber f s ≃ₜ CurveFiber f t :=
  (show FamilyChart f t (CurveFiber f s) from ⟨b.U,b.openSet,ht,b.chart,b.over⟩).fiber

theorem local_top_rank (family : SmoothProjectiveCurves f) (s : S) :
    ∀ᶠ t in 𝓝 s, Module.finrank ℂ (TopOne (CurveFiber f s)) =
      Module.finrank ℂ (TopOne (CurveFiber f t)) := by
  obtain ⟨_,_,b,_⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
  filter_upwards [b.openSet.eventually_mem b.center] with t ht
  exact (transport (fiberTransport b ht)).finrank_eq.symm

variable [T2Space X]

theorem local_hodge_dimensions (family : SmoothProjectiveCurves f)
    [cs : ∀ t, ChartedSpace (Coord 1) (CurveFiber f t)]
    [cm : ∀ t, IsManifold 𝓘(ℂ, Coord 1) ∞ (CurveFiber f t)] (s : S) :
    let _ : ∀ t, CompactSpace (CurveFiber f t) := fun t =>
      (CompactFamilyCharts.compact_regular family t).1
    ∃ g : ℕ, ∀ᶠ t in 𝓝 s,
      FiniteDimensional ℂ (CurveDifferentials (CurveFiber f t)) ∧
      FiniteDimensional ℂ (TopOne (CurveFiber f t)) ∧
      FiniteDimensional ℂ (HolOne 1 (CurveFiber f t)) ∧
      Function.Surjective (projection 1 (CurveFiber f t)) ∧
      Module.finrank ℂ (TopOne (CurveFiber f t)) = 2 * g ∧
      Module.finrank ℂ (HolOne 1 (CurveFiber f t)) = g ∧
      Module.finrank ℂ (CurveDifferentials (CurveFiber f t)) = g := by
  let _ : ∀ t, CompactSpace (CurveFiber f t) := fun t =>
    (CompactFamilyCharts.compact_regular family t).1
  refine ⟨Module.finrank ℂ (HolOne 1 (CurveFiber f s)),?_⟩
  obtain ⟨_,_,b,_⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
  filter_upwards [b.openSet.eventually_mem b.center] with t ht
  have hh := (homeomorphic_rank (fiberTransport b ht)).symm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := curve_cohomology (C := CurveFiber f t)
  exact ⟨h₁,h₂,h₃,h₄,h₅.trans (congrArg (2 * ·) hh),hh,h₆.trans hh⟩

/-- The complex structures are furnished by one adapted submersion atlas.
The cohomology groups use the unrestricted-function resolution on the
actual fibers, and the first Hodge term consists of holomorphic differentials
with the vertical Jacobian law in every projection chart. -/
theorem family_hodge_rank {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X]
    [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S] (family : SmoothProjectiveCurves f)
    (hf : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,E) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E) :
    ∃ cs : ∀ t, ChartedSpace (Coord 1) (CurveFiber f t),
      letI := cs
      (∀ t, MDifferentiable 𝓘(ℂ, Coord 1) 𝓘(ℂ,D)
        (fun x : CurveFiber f t => x.val)) ∧
      ∃ cm : ∀ t, IsManifold 𝓘(ℂ, Coord 1) ∞ (CurveFiber f t),
        letI := cm
        let _ : ∀ t, CompactSpace (CurveFiber f t) := fun t =>
          (CompactFamilyCharts.compact_regular family t).1
        ∀ s, ∃ g : ℕ, ∀ᶠ t in 𝓝 s,
          FiniteDimensional ℂ (CurveDifferentials (CurveFiber f t)) ∧
          FiniteDimensional ℂ (TopOne (CurveFiber f t)) ∧
          FiniteDimensional ℂ (HolOne 1 (CurveFiber f t)) ∧
          Function.Surjective (projection 1 (CurveFiber f t)) ∧
          Module.finrank ℂ (TopOne (CurveFiber f t)) = 2 * g ∧
          Module.finrank ℂ (HolOne 1 (CurveFiber f t)) = g ∧
          Module.finrank ℂ (CurveDifferentials (CurveFiber f t)) = g := by
  obtain ⟨U,k,hk⟩ := holomorphic_submersion_atlas (V := Coord 1) hf surj
    (by simpa [Coord] using dim)
  let cs : ∀ t, ChartedSpace (Coord 1) (CurveFiber f t) := fun t => k.fiberChartedSpace t
  let _ := cs
  let cm : ∀ t, IsManifold 𝓘(ℂ, Coord 1) ∞ (CurveFiber f t) := fun t =>
    k.fiber_isManifold_of_inverseHolomorphic t hk
  exact ⟨cs,fun t => k.fiberInclusion_mdifferentiableAt t hk,cm,
    fun s => local_hodge_dimensions (cs := cs) (cm := cm) family s⟩

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
