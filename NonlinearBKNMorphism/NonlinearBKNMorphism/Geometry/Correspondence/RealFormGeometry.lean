import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicOperators
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormConjugation

/-!
# Metric-adapted fields and the comoment hypotheses

The real form is specified by its smooth local sections and the
decomposition of the given Higgs field in those sections. All conjugates
below are constructed from the real form. The Hamiltonian test on a
proper bundle uses the actual symplectic form on each fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance realFormGeoBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance realFormGeoBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance realFormGeoBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance realFormGeoMeasV : MeasurableSpace V := borel V
local instance realFormGeoMeasY : MeasurableSpace Y := borel Y
local instance realFormGeoBorelV : BorelSpace V := ⟨rfl⟩
local instance realFormGeoBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

namespace AdaptedCoordinates.RealFormData

variable (r : RealFormData P θ)

/-- The real subspace on which the comoment is needed. -/
def InDomain (m : FiberComoment B V P.f) : Prop :=
  ∀ s, ∀ Z ∈ r.k s,
    (fun y : {x : X // P.f x = s} => ((realVertical P y.val (Z y)).val : B × V)) ∈ m.space s

/-- Assumption 4.2(i) on the fiberwise real form. -/
def IsHamiltonian (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f) : Prop :=
  ∀ s, ∀ Z ∈ r.k s,
    (fun y : {x : X // P.f x = s} => ((realVertical P y.val (Z y)).val : B × V)) ∈
      (RealFiber.slice P g H s).hamiltonians

theorem inDomain_iff (h : FiberNormalized P g H m) :
    r.InDomain m ↔ r.IsHamiltonian g H := by
  unfold InDomain IsHamiltonian
  rw [h.1]

theorem generators_hamiltonian (h : r.IsHamiltonian g H) :
    ∀ s b, FiberComoment.along P.f (realField θ r.conjugate b) s ∈
      (RealFiber.slice P g H s).hamiltonians :=
  fun s b => h s _ (r.intrinsic_mem s b)

variable [PreconnectedSpace Y]
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))

include ha hd in
theorem relative : RelativePair H θ r.conjugate :=
  RelativePair.of_sections ha hd (r.frame_expansion.sections H)

theorem relative_of_operators {A : AlmostConnection P} {D : QuotientDbar P}
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) : RelativePair H θ r.conjugate :=
  (RelativePair.lifts_iff ha hd).mpr ⟨hA,hD,r.frame_expansion.sections H⟩

variable (hm : r.InDomain m)
    (hl : RelativeLaw g m) (he : Equivariant g m)
    (hp : m.Parallel H)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (hf : Linearization.RealChart.Flat (totalConnection P H θ r.conjugate r.smooth))
    (hg : PseudoFlat H θ)

include ha hd hm hl he hp ind ho hc in
/-- For 1.8 and its harmonic consequences. -/
theorem geometry : ComomentGeometry g H θ r.conjugate m Ω :=
  ⟨r.relative ha hd,r.domain hm,hl,hp,he,ind,ho,hc⟩

include ha hd hm hl he hf hg in
/-- For 6.10(i), stability is enough. -/
theorem stable (hs : StableDomain (P := P) H m) :
    StableOperators g H θ r.conjugate m :=
  ⟨r.relative ha hd,r.domain hm,hl,hs,he,hf,hg⟩

include ha hd hm hl he hp hf hg in
/-- For 6.10(ii), no extension of the relative form is needed. -/
theorem parallel (hw : PreservesFiberForm g H) :
    ParallelOperators g H θ r.conjugate m :=
  ⟨r.relative ha hd,r.domain hm,hl,hp,he,hw,hf,hg⟩

end AdaptedCoordinates.RealFormData

namespace AdaptedCoordinates.RealFormData

variable [ConnectedSpace Y] (r : RealFormData P θ)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (hp : IsProperMap P.f)
    (hm : r.IsHamiltonian g H)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)

include ha hd hm in
theorem geometry_proper :
    ComomentGeometry g H θ r.conjugate (ProperAxes.moment hp ind ho hc) Ω :=
  ComomentGeometry.proper hp (r.relative ha hd) ind ho hc (r.generators_hamiltonian hm)

include ha hd hp hm in
theorem parallel_proper (hw : PreservesFiberForm g H)
    (hf : Linearization.RealChart.Flat (totalConnection P H θ r.conjugate r.smooth))
    (hg : PseudoFlat H θ) :
    ∃! m : FiberComoment B V P.f,
      FiberNormalized P g H m ∧ ParallelOperators g H θ r.conjugate m :=
  (r.relative ha hd).parallel_of_proper hp hw (r.generators_hamiltonian hm) hf hg

end AdaptedCoordinates.RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian
