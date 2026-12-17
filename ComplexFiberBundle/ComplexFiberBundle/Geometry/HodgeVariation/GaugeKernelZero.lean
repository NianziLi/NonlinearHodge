import ComplexFiberBundle.Geometry.HodgeVariation.ClassKernel
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeKernelTransport
import ComplexFiberBundle.Geometry.HodgeVariation.HorizontalFrameVelocity

noncomputable section
open Complex LieAlgebra Filter Set
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

set_option maxSynthPendingDepth 6

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

variable {X κ Q E B ι κ₀ : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PathConnectedSpace X] {j : CurveAtlas X κ} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

local notation "Λ" => LieCharts.ofComplex e L
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)

variable {A : Atlas Q E X G ι} {D : Charts X (Fin 2 → ℝ) κ₀}
    {u : FixedTensor ι E (Coord d)} {R : Set Q} {F : Frame A}
    {a : Connection (LieCharts.ofComplex e L) X} {c : κ → ℂ → G}

/-- In the horizontal reading of the rescaled fixed pair, the actual
gauge differential has zero kernel. -/
theorem gauge_kernel_zero (ss : SemisimpleGroup G)
    (U : FramedAtlas A j (H₀) u)
    (pr : Principal A D (H₀))
    (hg : ComplexSemisimple (H₀) (1 : G))
    (hu : fixedPair A (H₀) 1 B u) (hj : CurveCompatible j D)
    (σ : Cartan L K) (hR : Reduction A K R)
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R)
    (hd : ∀ i z, z ∈ (j.e i).target → ProductChart.Into (H₀) (c i) z)
    (hread : Interprets A (rescale higgsFactor u) R (H₀) 1 σ.adjoint a F) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ (P : HiggsData (U.asAdjoint pr hg)) (M : HitchinConnection P (U.asJet pr hg)),
    (∀ i z, z ∈ (j.e i).target → P.H.a i z = U.φ i z) →
    (∀ i z, z ∈ (j.e i).target → ∀ g, A.R g (U.σ i z) ∈ R →
      ∀ v, P.dag i z v = adjointAt (H₀) 1 g (σ.adjoint (adjointAt (H₀) 1 g⁻¹ v))) →
    M.A = chernCoefficient P (H₀) 1 c →
    ∀ s : Sec (U.asAdjoint pr hg), gaugeD P s = 0 → s = 0 := by
  intro P M hφ hdag hA
  refine gauge_zero_of_transport (L := Λ) (A := A) (D := D) (j := j) (u := u)
    (u' := rescale higgsFactor u) (a := a) (F := F) (adjoint := σ.adjoint)
    (R := R) ss U pr hg hread (P := P) M ?_
  intro i z hz f hproj hflat g v
  let γ := fun t : ℝ => z+t • v
  have h₀ : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  simp only [hA]
  exact flat_curve_velocity U pr hg hu hj σ hR
    (c := c) (fun i z hz => ⟨hc i z hz,hd i z hz⟩) P hz (hφ i z hz) (hdag i z hz)
    hproj hflat γ h₀ v hγ

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
