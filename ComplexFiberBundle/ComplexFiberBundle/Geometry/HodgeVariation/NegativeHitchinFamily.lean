import ComplexFiberBundle.Geometry.HodgeVariation.NegativeHiggsFrames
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
    {m : ℕ} {κ₁ W : Type*} {l : CurveAtlas S κ₁}

/-- Read the negative Higgs field in each fixed fiber, then reverse the
Higgs sign in the resulting solution, keeping the reduction and Chern
connection. This gives the positive coefficient in the original atlas. -/
theorem negative_hitchin_family
    (pr : Principal A D H) (hj : CurveCompatible l D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G)
    (B : Module.Basis (Fin m) ℂ (Coord (Λ).dim))
    (χ : GoodFiber F A j.e H 1 → FlatClass Λ S)
    (hχ : ∀ x, Isom.reads σ.adjoint K Λ x.val.val (χ x))
    (x : W → GoodFiber F A j.e H 1)
    (r : W → Subtype (stablePair A j.e H 1 F))
    (hx : ∀ w, Quot.mk _ (r w) = (x w).val.val)
    (U : ∀ w, FramedAtlas A l H (r w).val) :
    let hg := LieCharts.complexSemisimple Λ ss
    letI : LieRing (Coord (Λ).dim) := hg.chartRing
    letI : LieAlgebra ℂ (Coord (Λ).dim) := hg.chartAlgebra
    let Q := fun w => (U w).asPrincipal pr hg B
    ∃ (p : ∀ w, HiggsData (Q w).adjoint) (J : ∀ w, PrincipalJet (Q w).adjoint)
      (c : ∀ w, HitchinConnection (p w) (J w)),
      ∀ w, (p w).H.a = (U w).table ∧ (J w).delta = (U w).principalDelta pr 1 ∧
        (∀ s : Sec (Q w).adjoint, gaugeD (p w) s = 0 → s = 0) ∧
        ∃ (y : GoodFiber F A j.e H 1) (a : Connection Λ S) (R : Set P)
          (f : Isom.Frame A) (g : κ₁ → ℂ → G),
          y.val.val = Quot.mk _
            (⟨_,Isom.rescale_stable (a := -higgsFactor)
              (by simp [higgsFactor,Complex.I_ne_zero]) (r w).property⟩ :
                Subtype (stablePair A j.e H 1 F)) ∧
          Quot.mk (Gauge Λ S) a = χ y ∧ Isom.Reduction A K R ∧
          Isom.Interprets A (Isom.rescale (-higgsFactor) (r w).val) R H 1 σ.adjoint a f ∧
          (∀ i z, z ∈ (l.e i).target →
            A.R (g i z) ((U w).σ i z) ∈ R ∧ ProductChart.Into H (g i) z) ∧
          (c w).A = chernCoefficient (p w) H 1 g ∧
          (∀ i z, z ∈ (l.e i).target → ∀ h, A.R h ((U w).σ i z) ∈ R → ∀ v,
            (p w).dag i z v = adjointAt H 1 h (σ.adjoint (adjointAt H 1 h⁻¹ v))) := by
  intro hg
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro Q
  have ht (w : W) :
      ∃ (p : HiggsData (Q w).adjoint) (J : PrincipalJet (Q w).adjoint)
        (c : HitchinConnection p J),
        p.H.a = (U w).table ∧ J.delta = (U w).principalDelta pr 1 ∧
        (∀ s : Sec (Q w).adjoint, gaugeD p s = 0 → s = 0) ∧
        ∃ (y : GoodFiber F A j.e H 1) (a : Connection Λ S) (R : Set P)
          (f : Isom.Frame A) (g : κ₁ → ℂ → G),
          y.val.val = Quot.mk _
            (⟨_,Isom.rescale_stable (a := -higgsFactor)
              (by simp [higgsFactor,Complex.I_ne_zero]) (r w).property⟩ :
                Subtype (stablePair A j.e H 1 F)) ∧
          Quot.mk (Gauge Λ S) a = χ y ∧ Isom.Reduction A K R ∧
          Isom.Interprets A (Isom.rescale (-higgsFactor) (r w).val) R H 1 σ.adjoint a f ∧
          (∀ i z, z ∈ (l.e i).target →
            A.R (g i z) ((U w).σ i z) ∈ R ∧ ProductChart.Into H (g i) z) ∧
          c.A = chernCoefficient p H 1 g ∧
          (∀ i z, z ∈ (l.e i).target → ∀ h, A.R h ((U w).σ i z) ∈ R → ∀ v,
            p.dag i z v = adjointAt H 1 h (σ.adjoint (adjointAt H 1 h⁻¹ v))) := by
    have e₁ : (Q w).adjoint = (U w).asAdjoint pr hg := (U w).principal_frames_eq pr ss B
    rw [e₁]
    have hn : -higgsFactor ≠ 0 := by simp [higgsFactor,Complex.I_ne_zero]
    let y := Isom.scaleGood hn F A j.e H 1 (x w)
    have he : y.val.val = Quot.mk _
        (⟨_,Isom.rescale_stable hn (r w).property⟩ : Subtype (stablePair A j.e H 1 F)) := by
      change Isom.scaleClass hn (x w).val.val = _
      rw [← hx w]
      rfl
    have hq := hχ y
    rw [he] at hq
    have hr : Isom.ClassReading A (Isom.rescale (-higgsFactor) (r w).val) H 1 σ.adjoint K Λ (χ y) :=
      hq
    have hu := Isom.rescale_fixed (-1) (r w).property.1
    rw [← rescale_negative] at hr
    obtain ⟨R,M,hker,a,K',f,g,eq,hR,hI,hg',hc,_,hdag⟩ :=
      (U w).negative.hitchin_of_class_reading pr hu hj σ ss hr
    have hI' : Isom.Interprets A (Isom.rescale (-higgsFactor) (r w).val) K' H 1 σ.adjoint a f := by
      rw [← rescale_negative]
      exact hI
    let p := (⟨(U w).negative.asHiggs pr hg hu,R⟩ : HiggsData ((U w).asAdjoint pr hg))
    refine ⟨oppositeData p,(U w).asJet pr hg,oppositeConnection M,?_,rfl,
      opposite_kernel p hker,y,a,K',f,g,he,eq,hR,hI',hg',hc,hdag⟩
    exact funext fun i => funext fun z => negative_table (U w) i z
  choose p J c h using ht
  exact ⟨p,J,c,h⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

