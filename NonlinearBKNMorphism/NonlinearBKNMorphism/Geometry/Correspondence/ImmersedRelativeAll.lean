import NonlinearBKNMorphism.Geometry.Correspondence.ZeroExterior

/-!
# Relative correspondence with zero-dimensional base or source

When the base has dimension zero the entire immersed tangent is vertical.
Fiberwise complex linearity therefore implies complex linearity everywhere.
When the source has dimension zero its contribution to the tangential
anomaly is an empty sum.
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

local instance relativeAllBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance relativeAllDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable (c : (x : X) → Presentation g H θ θbar x R (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (pres : PreservesFiberForm g H)
    {m : FiberComoment B V P.f} (ρ : FiberAction c m)
    (law : RelativeLaw g m) (par : m.Parallel H)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs

section EmptyBase

variable {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P} (F : ImmersedFamily I D T)

/-- The tangent of the immersion is vertical, regardless of its dimension. -/
theorem flat_of_empty_base (hz : Module.finrank ℂ B = 0) (K : Horizontal P) :
    F.IsFlat K := by
  intro x v
  rw [empty_vector hz (F.π x v),map_zero,sub_zero]
  exact ⟨v,empty_vector hz _,rfl⟩

/-- The vertical holomorphicity equation suffices for the Higgs condition. -/
theorem higgs_of_empty_base (hz : Module.finrank ℂ B = 0) (A : HiggsTensor P) :
    F.IsHiggs A := by
  intro x v
  have h (w : D) : F.du x (Complex.I • w) = I.J (F.u x) (F.du x w) :=
    F.hol x w (empty_vector hz _)
  have h₀ : F.InFiber x 0 := ⟨0,map_zero _,map_zero _⟩
  constructor
  · rw [← h,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,add_neg_cancel,smul_zero]
    exact h₀
  · rw [empty_vector hz (F.π x v),map_zero]
    exact h₀

end EmptyBase

section Family

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [IsManifold 𝓘(ℝ,B × W) ∞ T] [T2Space T] [CompactSpace T]
    (F : ImmersedFamily (inducedJ P H) (B × W) T)

include hf hg pres ρ law par in
/-- The base volume and all horizontal Stokes data are obtained from
the original Hermitian form with closed penultimate power. -/
theorem relative_flat_of_base_power_all [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  by_cases hn : 0 < Module.finrank ℂ B
  · exact relative_flat_of_base_power c hs hf hg pres ρ law par F ωS hS hn hd flat
  exact F.higgs_of_empty_base (Nat.eq_zero_of_not_pos hn) θ₀

section HermitianSource

variable [SecondCountableTopology T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    (ωT : Subfibrations.TwoForm (B × W) T)
    (hT : Subfibrations.Hermitian (baseComplex (B × W) T) ωT)

include hf hg pres ρ law par hT in
/-- A semi-Kähler source supplies the same integration data. -/
theorem relative_flat_of_source_power_all
    (hd : ClosedPowerOn ωT (Module.finrank ℂ (B × W) - 1))
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  by_cases hn : 0 < Module.finrank ℂ (B × W)
  · exact relative_flat_of_source_power c hs hf hg pres ρ law par F ωT hT hn hd flat
  exact (F.empty (Nat.eq_zero_of_not_pos hn) θ₀ H₀).2

variable [MeasurableSpace T] [BorelSpace T] [MeasurableSpace (B × W)] [BorelSpace (B × W)]

local notation "J₀" => F.jet θ₀ H₀ (verticalModel g)
local notation "N₀" => Frame.sampled (fun x => RelativeJet.op ((J₀) x)) (unitaryFrame ωT hT)
local notation "F₀" => (fun x => RelativeJet.tangent ((J₀) x))

include hf hg pres ρ law par in
/-- Combining Theorems 5.34 and 5.35. The integral of the tangential
anomaly of a flat immersed family vanishes for every semi-Kähler metric
on its compact source. -/
theorem integrated_anomaly_zero_all
    (hd : ClosedPowerOn ωT (Module.finrank ℂ (B × W) - 1))
    (flat : F.IsFlat H₀) :
    (∫ x, Frame.anomaly (N₀) (F₀) x ∂wedgeVolume ωT hT) = 0 := by
  by_cases hn : 0 < Module.finrank ℂ (B × W)
  · exact integrated_anomaly_zero c hs hf hg pres ρ law par F ωT hT hn hd flat
  let _ : IsEmpty (Fin (Module.finrank ℂ (B × W))) := by
    rw [Nat.eq_zero_of_not_pos hn]
    infer_instance
  simp [Frame.anomaly]

end HermitianSource
end Family

include hf hg ρ law par in
/-- The relative dimension zero case allows ramification of the
projection. The criterion is independent of any extension of the
vertical form. -/
theorem relative_flat_multisection_all
    {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    {T : Type t} [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    (F : HolomorphicLift (inducedJ P H) D T)
    (ωT : Subfibrations.TwoForm D T)
    (hT : Subfibrations.Hermitian (baseComplex D T) ωT)
    (hd : ClosedPowerOn ωT (Module.finrank ℂ D - 1))
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  by_cases hn : 0 < Module.finrank ℂ D
  · exact relative_flat_multisection c hs hf hg ρ law par F ωT hT hn hd flat
  exact (F.empty (Nat.eq_zero_of_not_pos hn) θ₀ H₀).2

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
