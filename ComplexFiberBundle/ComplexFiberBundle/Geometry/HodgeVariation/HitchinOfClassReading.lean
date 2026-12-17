import ComplexFiberBundle.Geometry.HodgeVariation.CompactFrameMetric
import ComplexFiberBundle.Geometry.HodgeVariation.CompactFrameLift
import ComplexFiberBundle.Geometry.HodgeVariation.ChernCoefficientGlue
import ComplexFiberBundle.Geometry.HodgeVariation.InterpretedCurvature
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeKernelZero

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


open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap

variable [CompleteSpace F] [CompactSpace S] [T2Space S] [PathConnectedSpace S]

/-- A reading of the scaled Higgs tensor in its actual irreducible
flat class produces a Hitchin connection for the specified frames.
Its Chern coefficient uses the same compact reduction that occurs
in the reading, and its infinitesimal gauge stabilizer vanishes. -/
theorem hitchin_of_class_reading (U : FramedAtlas A j H u)
    (pr : Principal A D H) (hu : fixedPair A H 1 F u) (hj : CurveCompatible j D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G) {q : FlatClass Λ S}
    (hq : Isom.ClassReading A (Isom.rescale higgsFactor u) H 1 σ.adjoint K Λ q) :
    let hg := LieCharts.complexSemisimple Λ ss
    letI : LieRing (Coord (Λ).dim) := hg.chartRing
    letI : LieAlgebra ℂ (Coord (Λ).dim) := hg.chartAlgebra
    ∃ r : CompactReduction (U.asAdjoint pr hg),
      let p : HiggsData (U.asAdjoint pr hg) := ⟨U.asHiggs pr hg hu,r⟩
      ∃ M : HitchinConnection p (U.asJet pr hg),
        (∀ s : Sec (U.asAdjoint pr hg), gaugeD p s = 0 → s = 0) ∧
        ∃ (a : Connection Λ S) (R : Set P) (f : Isom.Frame A) (c : κ → ℂ → G),
          Quot.mk (Gauge Λ S) a = q ∧ Isom.Reduction A K R ∧
          Isom.Interprets A (Isom.rescale higgsFactor u) R H 1 σ.adjoint a f ∧
          (∀ i z, z ∈ (j.e i).target →
            A.R (c i z) (U.σ i z) ∈ R ∧ ProductChart.Into H (c i) z) ∧
          M.A = chernCoefficient p H 1 c ∧
          (∀ i z, z ∈ (j.e i).target → ∀ v, r.frame i z v = adjointAt H 1 (c i z) v) ∧
          (∀ i z, z ∈ (j.e i).target → ∀ g, A.R g (U.σ i z) ∈ R → ∀ v,
            p.dag i z v = adjointAt H 1 g (σ.adjoint (adjointAt H 1 g⁻¹ v))) := by
  intro hg
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  obtain ⟨a,eq,R,hR,f,hread⟩ := hq.exists_connection
  obtain ⟨c,hc⟩ := Isom.compact_frame_lift U pr hg hu σ ss hR
  have hr (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) := (hc i z hz).1
  have hd (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) : ProductChart.Into H (c i) z :=
    (hc i z hz).2
  obtain ⟨r,kill,hframe,hdag⟩ := U.compact_frame_metric pr σ ss hu hR c hr hd
  let p : HiggsData (U.asAdjoint pr hg) := ⟨U.asHiggs pr hg hu,r⟩
  have hφ : ∀ i z, z ∈ (j.e i).target → p.H.a i z = U.φ i z :=
    fun _ _ hz => U.table_eq hz
  have hm := chernCoefficient_metric hg p c hd hframe
  have hh : ∀ i z, z ∈ (j.e i).target → DbarAt (higgsPart p i) z 0 := by
    intro i z hz l
    rw [map_zero]
    apply ScalarBar.ofHol
    simp only [higgsPart,map_smul,smul_eq_mul]
    exact (differentiableAt_const _).mul (U.table_hol i z hz l)
  let M : HitchinConnection p (U.asJet pr hg) :=
    { killing := kill
      A := chernCoefficient p H 1 c
      off := chernCoefficient_off p H 1 c
      smooth := chernCoefficient_smooth hg p c hd
      glue := metric_glue (D := U.asJet pr hg) kill hm
      metric := hm
      holomorphic := hh
      curvature := interpreted_curvature U pr hg hu hj σ hR hc hread p hφ hdag hframe }
  refine ⟨r,M,?_,a,R,f,c,eq,hR,hread,hc,rfl,hframe,hdag⟩
  exact gauge_kernel_zero ss U pr hg hu hj σ hR hr hd hread p M hφ hdag rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
