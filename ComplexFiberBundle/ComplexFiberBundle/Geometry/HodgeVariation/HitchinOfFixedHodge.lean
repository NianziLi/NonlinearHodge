import ComplexFiberBundle.Geometry.HodgeVariation.HitchinOfClassReading
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarFamilies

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

/-- Apply the given fixed-curve Hodge correspondence on the smooth locus
itself. The scalar automorphism is used only inside this locus. -/
theorem hitchin_of_fixed_hodge (U : FramedAtlas A j H u)
    (pr : Principal A D H) (hu : stablePair A j.e H 1 F u) (hj : CurveCompatible j D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G)
    (χ : GoodFiber F A j.e H 1 → FlatClass Λ S)
    (hχ : ∀ x, Isom.reads σ.adjoint K Λ x.val.val (χ x))
    (x : GoodFiber F A j.e H 1)
    (hx : x.val.val = Quot.mk _ (⟨u,hu⟩ : Subtype (stablePair A j.e H 1 F))) :
    let hg := LieCharts.complexSemisimple Λ ss
    letI : LieRing (Coord (Λ).dim) := hg.chartRing
    letI : LieAlgebra ℂ (Coord (Λ).dim) := hg.chartAlgebra
    ∃ r : CompactReduction (U.asAdjoint pr hg),
      let p : HiggsData (U.asAdjoint pr hg) := ⟨U.asHiggs pr hg hu.1,r⟩
      ∃ M : HitchinConnection p (U.asJet pr hg),
        (∀ s : Sec (U.asAdjoint pr hg), gaugeD p s = 0 → s = 0) ∧
        ∃ (y : GoodFiber F A j.e H 1) (a : Connection Λ S) (R : Set P)
          (f : Isom.Frame A) (c : κ → ℂ → G),
          y.val.val = Quot.mk _
            (⟨_,Isom.rescale_stable (a := higgsFactor)
              (by simp [higgsFactor,Complex.I_ne_zero]) hu⟩ : Subtype (stablePair A j.e H 1 F)) ∧
          Quot.mk (Gauge Λ S) a = χ y ∧ Isom.Reduction A K R ∧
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
  have hn : higgsFactor ≠ 0 := by simp [higgsFactor,Complex.I_ne_zero]
  let y := Isom.scaleGood hn F A j.e H 1 x
  have he : y.val.val = Quot.mk _
      (⟨_,Isom.rescale_stable hn hu⟩ : Subtype (stablePair A j.e H 1 F)) := by
    change Isom.scaleClass hn x.val.val = _
    rw [hx]
    rfl
  have hq := hχ y
  rw [he] at hq
  have hread : Isom.ClassReading A (Isom.rescale higgsFactor u) H 1 σ.adjoint K Λ (χ y) :=
    hq
  obtain ⟨r,M,hker,a,R,f,c,eq,rest⟩ := U.hitchin_of_class_reading pr hu.1 hj σ ss hread
  exact ⟨r,M,hker,y,a,R,f,c,he,eq,rest⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
