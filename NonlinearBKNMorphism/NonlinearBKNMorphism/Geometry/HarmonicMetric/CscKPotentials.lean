import NonlinearBKNMorphism.Geometry.HarmonicMetric.OverlapPotentials
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RelativeCscK

/-! # Relative cscK representatives from smooth local potentials -/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance potentialFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

namespace FiberClass

local notation "F" s => Fiber C hC hD s
local notation "ιF" => inc C hC hD
variable (L : Bochner.Line.Atlas (B × E) X)

open NonlinearBKNMorphism.Polarized.Principal

/-- The cscK equation for a potential on one fiber. The normalization
is that of the metric change h ↦ h exp(-2πu) in FiberClass.scale. -/
def CscKPotential (s : S) (u : X → ℝ) : Prop :=
  ∃ (ωF : TwoForm E (F s)) (h : Subfibrations.Hermitian (baseComplex E (F s)) ωF),
    (∀ (x : F s) (a b : E), val ωF x ![a,b] =
      val (pullTwo E (ιF s) L.c₁) x ![a,b] + val (ddc E (u ∘ ιF s)) x ![a,b] / 2) ∧
    ∀ x y, tr ωF h (Model.atlas _ h).c₁ x = tr ωF h (Model.atlas _ h).c₁ y

theorem potential_on_fiber (s : S) (u v : X → ℝ)
    (he : ∀ x, P.f x = s → u x = v x) (h : CscKPotential C hC hD L s u) :
    CscKPotential C hC hD L s v := by
  have huv : u ∘ ιF s = v ∘ ιF s := funext fun x => he _ (inc_eq C hC hD s x)
  unfold CscKPotential at *
  rw [← huv]
  exact h

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

/-- A single smooth potential solving the fiber equations produces a
closed representative in the specified total-space Chern class. -/
theorem relative_of_potential (u : X → ℝ) (hu : ContMDiff IR 𝓘(ℝ,ℝ) ∞ u)
    (h : ∀ s, CscKPotential C hC hD L s u) :
    RelativeCscK C hC hD L (scale L u hu).c₁ := by
  let N := scale L u hu
  refine ⟨N.smooth_c₁,N.closed_c₁,N.type_c₁,N.c₁_metric_exact L rfl rfl,?_⟩
  intro s
  obtain ⟨ωF,hωF,hv,hsc⟩ := h s
  have eq : pullTwo E (ιF s) (scale L u hu).c₁ = ωF := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    have hev := (evaluation C hC hD L u hu s x (v 0) (v 1)).trans (hv x (v 0) (v 1)).symm
    have hpair : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    rw [← hpair]
    exact hev
  rw [eq]
  exact ⟨hωF,hsc⟩

variable [CompactSpace S]

/-- The local analytic input in the construction of a relative cscK form. -/
def LocalCscKPotentials : Prop :=
  ∀ s, ∃ (U : Set S) (u : X → ℝ), IsOpen U ∧ s ∈ U ∧
    (∀ x, P.f x ∈ U → ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ u x) ∧
    ∀ t ∈ U, CscKPotential C hC hD L t u

/-- Global step in the construction cited in Example 3.7. The two local
inputs are explicit. The deformation theory supplying local solutions
and smooth paths under the constant-dimension hypothesis is external. -/
theorem relative_of_local_paths
    (loc : LocalCscKPotentials C hC hD L)
    (paths : SmoothPaths P (CscKPotential C hC hD L)) :
    ∃ ωX : TwoForm A X, RelativeCscK C hC hD L ωX := by
  obtain ⟨u,hu,h⟩ := glue_potentials P (CscKPotential C hC hD L)
    (potential_on_fiber C hC hD L) loc paths
  exact ⟨_,relative_of_potential C hC hD L u hu h⟩

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
local instance potentialBaseReal : IsManifold IB ∞ S := realBaseSmooth B S

/-- One representative works simultaneously for all smooth sections. -/
theorem degree_of_local_paths {q : ℕ} (e : PowerIso C L q)
    (loc : LocalCscKPotentials C hC hD L)
    (paths : SmoothPaths P (CscKPotential C hC hD L))
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    ∃ ωX : TwoForm A X, RelativeCscK C hC hD L ωX ∧
      ∀ (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
        (u : SmoothSection B E P.f),
        wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
          (q : ℝ) * tangentDegree R hR hD k Ω hΩ u := by
  obtain ⟨ωX,h⟩ := relative_of_local_paths C hC hD L loc paths
  exact ⟨ωX,h,(degree_relative_cscK C hC hD L Ω hΩ e h hn hd).2⟩

end FiberClass
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
