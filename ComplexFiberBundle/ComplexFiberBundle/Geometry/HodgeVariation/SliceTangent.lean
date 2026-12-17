import ComplexFiberBundle.Geometry.HodgeVariation.JointRealTest
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitRowsRotation
import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionOrbit
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
open TensorJet FramedJet CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)

    (hb : b ∈ U) {φ : ι → ℂ → Z}
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)

open BundleTypes

open MeasureTheory
variable {α : Type} [Fintype α] {W : α → Set ℂ}

/-- Smooth infinitesimal orbit values in a given family of chart disks. -/
def orbitRows (C : Coordinates A H e D) (φ : ι → ℂ → Z)
    (w : FixedTensor ν (ℂ × Z) Z) (i : α → ι)
    (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ)) (μ : ∀ a, Measure (W a)) (n : ℕ) :
    Set (JetSpace μ n) :=
  {y | ∃ X : fields A, Rows i l y (readValue C φ (fixedOrbit A w X))}

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include h hb in
theorem orbitRows_rotate (hn : Normal C R θ b φ)
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ)) (μ : ∀ a, Measure (W a)) (n : ℕ) :
    ∀ y ∈ orbitRows C φ (fixedTensorAt R θ b) i l μ n,
      Complex.I • y ∈ orbitRows C φ (fixedTensorAt R θ b) i l μ n := by
  rintro y ⟨X,hy⟩
  rw [fixedOrbit_eq h hb] at hy
  obtain ⟨X',hy'⟩ := orbit_rows_rotation C h hb hn i hw l μ n X y hy
  exact ⟨X',by rwa [fixedOrbit_eq h hb]⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
