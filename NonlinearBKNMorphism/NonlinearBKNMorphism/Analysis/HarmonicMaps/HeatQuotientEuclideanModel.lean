import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantHadamardQuotient
import NonlinearBKNMorphism.Analysis.HarmonicMaps.RemodelHarmonicTarget
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean charts for the compact real form quotient

Only the coordinate model of the quotient is replaced. No inner product
is required to induce the prescribed norm on the Lie group model.
-/
noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition515
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
namespace ComplexFiberBundle.Analysis.HarmonicMaps
open CompactRealFormMetricDescent CartanGeometry

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- The compact real form is used through its smooth inclusion and
the real direct sum of its Lie algebra and its imaginary multiple.
Maximal compactness and simple connectivity are proved consequences. -/
theorem invariantHadamardEuclideanQuotient
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]
    (hG : IsComplexReductive E G) (K : Subgroup G) [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K] [CompactSpace K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E K.subtype z.1 + Complex.I • differential X E K.subtype z.2)) :
    SimplyConnectedSpace (G ⧸ K) ∧ ∃ n : ℕ,
      let W := EuclideanSpace ℝ (Fin n)
      ∃ a : ChartedSpace W (G ⧸ K),
      letI := a
      ∃ hman : IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K),
      letI := hman
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K) ∧
      SmoothQuotientSections E K W ∧
      ∃ h, IsSmoothRiemannianMetric W h ∧
        (∀ (b : G) (q : G ⧸ K) (v w : W),
          h (b • q) (chartDifferential W W (fun p : G ⧸ K => b • p) q v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) q w) = h q v w) ∧
        Hadamard.GeodesicallyComplete h ∧ Hadamard.NPC h := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨W₀,a₀,hman₀,hπ₀,hs₀⟩ := realFormQuotientCharts hG K hc
  let n := Module.finrank ℝ W₀
  let W := EuclideanSpace ℝ (Fin n)
  let e : W₀ ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  let a := Remodel.charts e (G ⧸ K)
  have hman : IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K) := Remodel.manifold e
  have hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K) :=
    fun g => Remodel.post e (hπ₀ g)
  have hs : SmoothQuotientSections E K W := by
    intro q
    obtain ⟨s,hd,he⟩ := hs₀ q
    exact ⟨s,Remodel.pre e hd,he⟩
  obtain ⟨h,hm,hinv,hJ,C,hn⟩ := complete_quotient X hG K hi hsplit W hπ hs
  exact ⟨compactRealFormSimplyConnected X hG K hc hi hsplit W hπ hs h hinv hJ hm C hn,
    n,a,hman,hπ,hs,h,hm,hinv,C,hn⟩

end ComplexFiberBundle.Analysis.HarmonicMaps
end
