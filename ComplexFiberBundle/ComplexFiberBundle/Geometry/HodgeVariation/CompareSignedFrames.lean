import ComplexFiberBundle.Geometry.HodgeVariation.ComparedFrameSolution
import ComplexFiberBundle.Geometry.HodgeVariation.ParallelFrameComparison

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
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {L : ComplexLieChart e} {K : Subgroup G}

variable {P E S ι κ κ₀ F : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {u : FixedTensor ι E (Coord d)} {R : Set P}
local notation "Λ" => LieCharts.ofComplex e L
local notation "H" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)

/-- Express the signed solution by an actual compact reduction and a
representative of the flat germ class, in the prescribed local frames. -/
def SignedFrame (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H 1) (σ : Isom.Cartan L K) (χ : FlatClass Λ S) :
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j (Coord (Λ).dim)} {p : HiggsData J} {I : PrincipalJet J},
    HitchinConnection p I → Prop := by
  intro _ _ J p _ C
  exact J = U.asAdjoint pr hg ∧ p.H.a = U.table ∧
    ∃ (a : Connection Λ S) (R : Set P) (f : Isom.Frame A) (c : κ → ℂ → G),
      Quot.mk (Gauge Λ S) a = χ ∧ Isom.Reduction A K R ∧
      Isom.Interprets A (Isom.rescale (-higgsFactor) u) R H 1 σ.adjoint a f ∧
      (∀ i z, z ∈ (j.e i).target →
        A.R (c i z) (U.σ i z) ∈ R ∧ ProductChart.Into H (c i) z) ∧
      C.A = chernCoefficient p H 1 c ∧
      (∀ i z, z ∈ (j.e i).target → ∀ h, A.R h (U.σ i z) ∈ R → ∀ v,
        p.dag i z v = adjointAt H 1 h (σ.adjoint (adjointAt H 1 h⁻¹ v)))

variable {κ' : Type*} {j' : CurveAtlas S κ'} {u' : FixedTensor ι E (Coord d)}

theorem SignedFrame.velocity (U : FramedAtlas A j H u)
    (pr : Principal A D H) (hg : ComplexSemisimple H 1)
    (hu : fixedPair A H 1 F u) (hj : CurveCompatible j D)
    (σ : Isom.Cartan L K) (χ : FlatClass Λ S) :
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j (Coord (Λ).dim)} {p : HiggsData J} {I : PrincipalJet J}
      (C : HitchinConnection p I),
    SignedFrame U pr hg σ χ C →
    J = U.asAdjoint pr hg ∧
    ∃ (a : Connection Λ S) (f : Isom.Frame A), Quot.mk (Gauge Λ S) a = χ ∧
      ReadsVelocity U pr hg a f (fun i z => C.A i z + -higgsPart p i z)
        (fun i z => -adjointPart p i z) := by
  intro _ _ J p I C h
  obtain ⟨eJ,hp,a,R,f,c,ha,hR,hi,hc,hA,hd⟩ := h
  refine ⟨eJ,a,f,ha,?_⟩
  subst J
  rw [hA]
  exact read_negative_velocity U pr hg hu hj σ hR hc p hp hd hi


/-- Signed readings of the same flat class on the two marked curves
give a smooth comparison in every pair of local frames. -/
theorem compare_signed_frames (U : FramedAtlas A j H u) (V : FramedAtlas A j' H u')
    (pr : Principal A D H) (hg : ComplexSemisimple H 1)
    (hu : fixedPair A H 1 F u) (hv : fixedPair A H 1 F u')
    (hj : CurveCompatible j D) (hj' : CurveCompatible j' D)
    (σ : Isom.Cartan L K) (χ : FlatClass Λ S)
    (hcoord : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z) :
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j (Coord (Λ).dim)} {p : HiggsData J} {I : PrincipalJet J}
      {J' : AdjointFrames j' (Coord (Λ).dim)} {p' : HiggsData J'} {I' : PrincipalJet J'}
      (C : HitchinConnection p I) (C' : HitchinConnection p' I'),
    SignedFrame U pr hg σ χ C → SignedFrame V pr hg σ χ C' → ComparedFrames C C' := by
  intro _ _ J p I J' p' I' C C' h h'
  obtain ⟨hJ,a,f,ha,h₀⟩ := SignedFrame.velocity U pr hg hu hj σ χ C h
  obtain ⟨hJ',a',f',ha',h₁⟩ := SignedFrame.velocity V pr hg hv hj' σ χ C' h'
  obtain ⟨M,hl,ht,hs,hd⟩ := parallel_frame_comparison h₀ h₁ (ha.trans ha'.symm) hcoord
    (flat_z_smooth C) (flat_bar_smooth p) (flat_z_smooth C') (flat_bar_smooth p')
  refine ⟨M,hl,?_,hs,hd⟩
  rw [hJ,hJ']
  exact ht

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
