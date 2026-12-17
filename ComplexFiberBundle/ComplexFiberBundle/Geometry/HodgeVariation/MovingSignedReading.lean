import ComplexFiberBundle.Geometry.HodgeVariation.CommonFrameRefinement
import ComplexFiberBundle.Geometry.HodgeVariation.CompareSignedFrames
import ComplexFiberBundle.Geometry.HodgeVariation.NegativeHiggsFrames
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsCentralFrames
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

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

/-- The compact reduction underlying the negative class reading also
solves the positive Hitchin equations in any prescribed holomorphic frames. -/
theorem signed_of_class_reading (V : FramedAtlas A j H u)
    (pr : Principal A D H) (hu : fixedPair A H 1 F u) (hj : CurveCompatible j D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G) {q : FlatClass Λ S}
    (hq : Isom.ClassReading A (Isom.rescale (-higgsFactor) u) H 1 σ.adjoint K Λ q) :
    let hg := LieCharts.complexSemisimple Λ ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∃ (p : HiggsData (V.asAdjoint pr hg)) (C : HitchinConnection p (V.asJet pr hg)),
      SignedFrame V pr hg σ q C := by
  intro hg _ _
  have hneg := Isom.rescale_fixed (-1) hu
  rw [← rescale_negative] at hq
  obtain ⟨R,M,_,a,K',f,g,eq,hR,hI,hg',hc,_,hdag⟩ :=
    V.negative.hitchin_of_class_reading pr hneg hj σ ss hq
  have hI' : Isom.Interprets A (Isom.rescale (-higgsFactor) u) K' H 1 σ.adjoint a f := by
    rw [← rescale_negative]
    exact hI
  let p := (⟨V.negative.asHiggs pr hg hneg,R⟩ : HiggsData (V.asAdjoint pr hg))
  refine ⟨oppositeData p,oppositeConnection M,rfl,?_,a,K',f,g,eq,hR,hI',hg',hc,hdag⟩
  exact funext fun i => funext fun z => negative_table V i z

/-- Refine the moving curve for the specified representative of its
fiber label, then realize its signed reading on this same curve. -/
theorem moving_signed_reading
    (pr : Principal A D H) (hj : CurveCompatible j D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G)
    (w : Fiber F A j.e H 1) (r : Subtype (stablePair A j.e H 1 F))
    (hr : Quot.mk _ r = w.val) {q : FlatClass Λ S}
    (hq : Isom.ClassReading A (Isom.rescale (-higgsFactor) r.val) H 1 σ.adjoint K Λ q) :
    let hg := LieCharts.complexSemisimple Λ ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧
      ∃ (V : FramedAtlas A l H r.val) (p : HiggsData (V.asAdjoint pr hg))
        (C : HitchinConnection p (V.asJet pr hg)), SignedFrame V pr hg σ q C := by
  intro hg _ _
  obtain ⟨l,hl,⟨V⟩⟩ := atlas_for_representative (j := j) w r hr
  exact ⟨l,hl,V,V.signed_of_class_reading pr r.property.1 (hl.curveCompatible hj) σ ss hq⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
