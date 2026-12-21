import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedMixed
import NonlinearBKNMorphism.Geometry.Correspondence.SourceCriterion

/-!
# Flat sub-fibrations with parallel comoment

For a compact immersed submersion the base supplies the frames for
horizontal Stokes. They can also be obtained by integrating the
penultimate power from the source. The proof uses the relative form,
its preservation, and parallelism of the comoment. In the case of a
ramified multisection, integration takes place directly on the source.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily
open MeasureTheory Graphs Graphs.Hamiltonian Bochner
open Coupling Sections SmoothMorphism Transgression Coupling.Global
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z t

variable {B V R : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

local instance immersedRelativeBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance immersedRelativeDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable (c : (x : X) → Presentation g H θ θbar x R (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (pres : PreservesFiberForm g H)
    {m : FiberComoment B V P.f} (ρ : FiberAction c m)
    (law : RelativeLaw g m) (par : m.Parallel H)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs

section Family

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [IsManifold 𝓘(ℝ,B × W) ∞ T] [T2Space T] [CompactSpace T]
    (F : ImmersedFamily (inducedJ P H) (B × W) T)

include hf hg pres ρ law par in
/-- Here the atlas and the comoment tests are required only on the
base and ambient bundle, respectively. -/
theorem relative_flat_of_balance [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} [τ.IsAddHaarMeasure] {A : VolumeAtlas σ τ}
    {a : ℕ} {G : Balanced A a} {b : S → Module.Basis (Fin a) ℂ B}
    (fc : FrameCharts G b)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart (A.patch i).chart.source)
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  let _ := (Module.Finite.trans (R := ℝ) ℂ W : FiniteDimensional ℝ W)
  let _ := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  let _ := borel (B × W)
  let _ : BorelSpace (B × W) := ⟨rfl⟩
  have hA : A.Regular := ⟨reg, fc.smooth, fc.density⟩
  have ch := A.jac_change fc.density (by
    intro i j
    apply contMDiffOn_iff_contDiffOn.mp
    refine ((reg j).of_le (by simp)).comp ((fc.smooth i).of_le (by simp) |>.mono ?_) ?_
    · exact fun _ ht => ht.1
    · exact fun _ ht => ht.2)
  have ind := connectionTwo_induces g H
  obtain ⟨μ,U,k,⟨C⟩⟩ := (F.projecting reg).adapted_smooth F.projection_diff _
    (SmoothTwo.pull F.smooth (connectionTwo_smooth g H)) (F.pull_nondegenerate_of_induces ind)
    fc.density ch fc.first fc.second (Module.finBasis ℝ (B × W)).addHaar
  exact relative_flat_of_charts c hs b hA hf hg (verticalModel g) F C pres ρ law par flat

include hf hg pres ρ law par in
/-- The base volume and all horizontal Stokes data are obtained from
the original Hermitian form with closed penultimate power. -/
theorem relative_flat_of_base_power [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  let _ := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  let _ := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  have hu := unitaryFrame_spec ωS hS
  have h := closedPower_of_plots hS hu (realReference B) hn hd
  have fc := powerFrameCharts hS hu (realReference B) hn h
  exact relative_flat_of_balance c hs hf hg pres ρ law par F fc
    (fun _ => contMDiffOn_chart) flat

section HermitianSource

variable [SecondCountableTopology T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    (ωT : Subfibrations.TwoForm (B × W) T)
    (hT : Subfibrations.Hermitian (baseComplex (B × W) T) ωT)

include hf hg pres ρ law par hT in
/-- A semi-Kähler source supplies the same integration data. -/
theorem relative_flat_of_source_power
    (hn : 0 < Module.finrank ℂ (B × W))
    (hd : ClosedPowerOn ωT (Module.finrank ℂ (B × W) - 1))
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  let _ := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  have : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W
  let _ := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  let _ := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  let _ := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  have hp := P.smooth.comp F.smooth
  have onto (x : T) : Function.Surjective (Global.D (B × W) B (P.f ∘ F.u) x) := by
    intro b
    obtain ⟨v,hv⟩ := F.onto x b
    exact ⟨v,(F.projection x v).symm.trans hv⟩
  have hol (x : T) (v : B × W) : Global.D (B × W) B (P.f ∘ F.u) x (Complex.I • v) =
      Complex.I • Global.D (B × W) B (P.f ∘ F.u) x v := by
    exact (F.projection x _).symm.trans ((map_smul (F.π x) Complex.I v).trans
      (congrArg (fun b : B => Complex.I • b) (F.projection x v)))
  obtain ⟨σ,A,hA,jac,⟨q⟩⟩ := tensor_of_submersion hT hn hd hp F.surj onto hol
  have fc := q.frameCharts jac hA
  exact relative_flat_of_balance c hs hf hg pres ρ law par F fc hA.forward flat

variable [MeasurableSpace T] [BorelSpace T] [MeasurableSpace (B × W)] [BorelSpace (B × W)]

local notation "J₀" => F.jet θ₀ H₀ (verticalModel g)
local notation "N₀" => Frame.sampled (fun x => RelativeJet.op ((J₀) x)) (unitaryFrame ωT hT)
local notation "F₀" => (fun x => RelativeJet.tangent ((J₀) x))

include hf hg pres ρ law par in
/-- Combining Theorems 5.34 and 5.35. The integral of the tangential
anomaly of a flat immersed family vanishes for every semi-Kähler metric
on its compact source. -/
theorem integrated_anomaly_zero
    (hn : 0 < Module.finrank ℂ (B × W))
    (hd : ClosedPowerOn ωT (Module.finrank ℂ (B × W) - 1))
    (flat : F.IsFlat H₀) :
    (∫ x, Frame.anomaly (N₀) (F₀) x ∂wedgeVolume ωT hT) = 0 := by
  have : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W
  let _ := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  let _ := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  exact (F.anomaly_of_power c hs hf hg (verticalModel g) (connectionTwo_induces g H)
    ωT hT hn hd ρ (law.canonical H) par (connectionTwo_smooth g H) flat).mp
    (relative_flat_of_source_power c hs hf hg pres ρ law par F ωT hT hn hd flat)

end HermitianSource
end Family

include hf hg ρ law par in
/-- The relative dimension zero case allows ramification of the
projection. The criterion is independent of any extension of the
vertical form. -/
theorem relative_flat_multisection
    {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    {T : Type t} [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    (F : HolomorphicLift (inducedJ P H) D T)
    (ωT : Subfibrations.TwoForm D T)
    (hT : Subfibrations.Hermitian (baseComplex D T) ωT)
    (hn : 0 < Module.finrank ℂ D) (hd : ClosedPowerOn ωT (Module.finrank ℂ D - 1))
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  let _ := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  let _ := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  exact F.flat_to_higgs_of_power c hs (connectionTwo_induces g H) hf hg
    (connectionTwo_smooth g H) (law.canonical H) par ωT hT hn hd ρ flat

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
