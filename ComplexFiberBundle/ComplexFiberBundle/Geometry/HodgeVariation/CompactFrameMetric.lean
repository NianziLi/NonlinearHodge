import ComplexFiberBundle.Geometry.HodgeVariation.CompactMetricFromFrames
import ComplexFiberBundle.Geometry.HodgeVariation.CartanRealAlgebra

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {L : ComplexLieChart e} {K : Subgroup G}

variable {P E S ι κ κ₀ F : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {u : FixedTensor ι E (Coord d)} {R : Set P}
local notation "Λ" => LieCharts.ofComplex e L
local notation "H" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)

/-- The reduction read from the compact cosets gives the genuine
Killing form and the adjoint in *every* local compact frame. -/
theorem compact_frame_metric (U : FramedAtlas A j H u) (pr : Principal A D H)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G) (hu : fixedPair A H 1 F u)
    (hr : Isom.Reduction A K R) (c : κ → ℂ → G)
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R)
    (hd : ∀ i z, z ∈ (j.e i).target → ProductChart.Into H (c i) z) :
    let hg := LieCharts.complexSemisimple Λ ss
    letI : LieRing (Coord (Λ).dim) := hg.chartRing
    letI : LieAlgebra ℂ (Coord (Λ).dim) := hg.chartAlgebra
    ∃ r : CompactReduction (U.asAdjoint pr hg),
      let p : HiggsData (U.asAdjoint pr hg) := ⟨U.asHiggs pr hg hu,r⟩
      (∀ a b : Coord (Λ).dim, r.pair a b = ∑ k, (Module.finBasis ℂ (Coord (Λ).dim)).coord k
        ⁅a,⁅b,(Module.finBasis ℂ (Coord (Λ).dim)) k⁆⁆) ∧
      (∀ i z, z ∈ (j.e i).target → ∀ v, r.frame i z v = adjointAt H 1 (c i z) v) ∧
      (∀ i z, z ∈ (j.e i).target → ∀ g, A.R g (U.σ i z) ∈ R → ∀ v,
        p.dag i z v = adjointAt H 1 g (σ.adjoint (adjointAt H 1 g⁻¹ v))) := by
  intro hg
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  obtain ⟨B,C,hσ,hB,hsy,had,hsq,hL,hR,hp,hgB,hK⟩ := cartan_real_algebra σ ss
  obtain ⟨r,hrB,hf,he⟩ :=
    reduction_of_frames U pr hg hu hr c hc hd B C σ.adjoint hσ hgB hK hsy had hsq hL hR hp
  refine ⟨r,?_,hf,he⟩
  rw [hrB]
  exact hB

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
