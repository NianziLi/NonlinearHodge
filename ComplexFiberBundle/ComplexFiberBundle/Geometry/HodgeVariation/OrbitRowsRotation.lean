import ComplexFiberBundle.Geometry.HodgeVariation.AxisOrbitReading
import ComplexFiberBundle.Geometry.HodgeVariation.JetRows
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

variable (hn : Normal C R θ b φ)
open MeasureTheory
variable {α : Type*} [Fintype α] {W : α → Set ℂ}


private theorem spatial_smul (r : List ℂ) (c : ℂ) (f : ℂ → ℂ) :
    spatial r (c • f) = c • spatial r f := by
  induction r with
  | nil => rfl
  | cons u r ih =>
    funext z
    dsimp only [spatial, Pi.smul_apply]
    rw [ih, fderiv_const_smul_field]
    rfl

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include hn hz in
theorem read_I (v : Values A Z) :
    readValue C φ (I A R b v) i z = Complex.I • readValue C φ v i z := by
  have h0 : readValue C φ 0 i z = 0 := by
    simp [readValue, hz, corrected]
  simpa only [sub_zero,h0] using read_rotate C i hz hn v 0

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include h hb hn in
/-- Rotation of the measured rows is represented by a single actual
smooth infinitesimal principal pullback, simultaneously in every row. -/
theorem orbit_rows_rotation
    (i : α → ι) (w : ∀ a, W a ⊆ (j.e (i a)).target)
    (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ))
    (μ : ∀ a, Measure (W a)) (n : ℕ)
    (X : fields A) (y : JetSpace μ n)
    (hy : Rows i l y (readValue C φ (orbitMap A R θ b X))) :
    ∃ X' : fields A, Rows i l (Complex.I • y) (readValue C φ (orbitMap A R θ b X')) := by
  have hm : I A R b (orbitMap A R θ b X) ∈ LinearMap.range (orbitMap A R θ b) :=
    I_preserves h hb (show orbitMap A R θ b X ∈ LinearMap.range (orbitMap A R θ b) from ⟨X,rfl⟩)
  obtain ⟨X',hX'⟩ := hm
  refine ⟨X',?_⟩
  rw [hX']
  intro a r
  change ∀ᵐ z : W a ∂(μ a), (Complex.I • y a r : Lp ℂ 2 (μ a)) z = _
  filter_upwards [hy a r,Lp.coeFn_smul Complex.I (y a r)] with z h₁ h₂
  let v := orbitMap A R θ b X
  have he : (fun x => l a (readValue C φ (I A R b v) (i a) x)) =ᶠ[𝓝 z.val]
      Complex.I • (fun x => l a (readValue C φ v (i a) x)) := by
    filter_upwards [(j.e (i a)).open_target.eventually_mem (w a z.property)] with x hx
    rw [read_I C (i a) hx hn, map_smul, Pi.smul_apply]
  rw [h₂, Pi.smul_apply, h₁, spatial_congr he, spatial_smul]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
