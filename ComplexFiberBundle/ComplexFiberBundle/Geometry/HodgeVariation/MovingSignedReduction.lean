import ComplexFiberBundle.Geometry.HodgeVariation.MovingSignedReading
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

/-- Keep the chosen reduction and the actual flat representative fixed
throughout construction of the Chern connection and compact adjoint. -/
theorem hitchin_at_reduction (U : FramedAtlas A j H u)
    (pr : Principal A D H) (hu : fixedPair A H 1 F u) (hj : CurveCompatible j D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G) (hR : Isom.Reduction A K R)
    (a : Connection Λ S) (f : Isom.Frame A)
    (hread : Isom.Interprets A (Isom.rescale higgsFactor u) R H 1 σ.adjoint a f) :
    let hg := LieCharts.complexSemisimple Λ ss
    letI : LieRing (Coord (Λ).dim) := hg.chartRing
    letI : LieAlgebra ℂ (Coord (Λ).dim) := hg.chartAlgebra
    ∃ r : CompactReduction (U.asAdjoint pr hg),
      let p : HiggsData (U.asAdjoint pr hg) := ⟨U.asHiggs pr hg hu,r⟩
      ∃ M : HitchinConnection p (U.asJet pr hg),
        (∀ s : Sec (U.asAdjoint pr hg), gaugeD p s = 0 → s = 0) ∧
        ∃ c : κ → ℂ → G,
          (∀ i z, z ∈ (j.e i).target →
            A.R (c i z) (U.σ i z) ∈ R ∧ ProductChart.Into H (c i) z) ∧
          M.A = chernCoefficient p H 1 c ∧
          (∀ i z, z ∈ (j.e i).target → ∀ v, r.frame i z v = adjointAt H 1 (c i z) v) ∧
          (∀ i z, z ∈ (j.e i).target → ∀ g, A.R g (U.σ i z) ∈ R → ∀ v,
            p.dag i z v = adjointAt H 1 g (σ.adjoint (adjointAt H 1 g⁻¹ v))) := by
  intro hg
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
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
  refine ⟨r,M,?_,c,hc,rfl,hframe,hdag⟩
  exact gauge_kernel_zero ss U pr hg hu hj σ hR hr hd hread p M hφ hdag rfl

/-- The positive solution of a prescribed moving representative
has the adjoint of the given reduction that interprets its negative class. -/
theorem moving_signed_reduction
    (pr : Principal A D H) (hj : CurveCompatible j D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G)
    (w : Fiber F A j.e H 1) (r : Subtype (stablePair A j.e H 1 F))
    (hr : Quot.mk _ r = w.val) (q : FlatClass Λ S) (K' : Set P)
    (hq : Isom.Reduction A K K' ∧ ∃ (a : Connection Λ S) (f : Isom.Frame A),
      Quot.mk (Gauge Λ S) a = q ∧
      Isom.Interprets A (Isom.rescale (-higgsFactor) r.val) K' H 1 σ.adjoint a f) :
    let hg := LieCharts.complexSemisimple Λ ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧
      ∃ (V : FramedAtlas A l H r.val) (p : HiggsData (V.asAdjoint pr hg))
        (C : HitchinConnection p (V.asJet pr hg)),
        SignedFrame V pr hg σ q C ∧ p.H.a = V.table ∧
          ∀ i z, z ∈ (l.e i).target → ∀ g, A.R g (V.σ i z) ∈ K' → ∀ v,
            p.dag i z v = adjointAt H 1 g (σ.adjoint (adjointAt H 1 g⁻¹ v)) := by
  intro hg _ _
  obtain ⟨hR,a,f,ha,hread⟩ := hq
  obtain ⟨l,hl,⟨V⟩⟩ := atlas_for_representative (j := j) w r hr
  have hneg := Isom.rescale_fixed (-1) r.property.1
  have hn := hread
  rw [← rescale_negative] at hn
  obtain ⟨R,M,_,c,hc,hA,_,hdag⟩ :=
    V.negative.hitchin_at_reduction pr hneg (hl.curveCompatible hj) σ ss hR a f hn
  let p := (⟨V.negative.asHiggs pr hg hneg,R⟩ : HiggsData (V.asAdjoint pr hg))
  have he : (oppositeData p).H.a = V.table :=
    funext fun i => funext fun z => negative_table V i z
  exact ⟨l,hl,V,oppositeData p,oppositeConnection M,
    ⟨rfl,he,a,K',f,c,ha,hR,hread,hc,hA,hdag⟩,he,hdag⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
