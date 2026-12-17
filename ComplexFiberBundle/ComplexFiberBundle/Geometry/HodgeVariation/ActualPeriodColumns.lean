import ComplexFiberBundle.Geometry.HodgeVariation.RealPeriodMatrix
import ComplexFiberBundle.Geometry.HodgeVariation.LocalZFrame

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000


open NonlinearHodge.PaperGeometry.Submersion
open MovingData

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


include surj dim in
/-- On a common neighborhood, integral coordinates generate the analytic
flat bundle. The quotient in these frames is a holomorphic matrix whose
columns give the real period isomorphism at every point of the neighborhood. -/
theorem actualPeriodColumns [∀ t, ConnectedSpace (CurveFiber f t)] (s : S) :
    ∃ (W : Opens S) (k : ℕ), s ∈ W ∧ Nonempty (LocalPeriodFrame hf family k W) := by
  obtain ⟨A,a,ha⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hf.mdifferentiable (by simp)) surj (by simpa [Coord] using dim)
  obtain ⟨V,k,u,hs,hu,_,hq⟩ := common_frame hf family a ha surj dim s
  obtain ⟨B,m,y,hs',hy⟩ := localZFrame family s
  have hm : m = k+k := by
    have e := ((flatTrivialization E (y s hs')).symm.trans
      (LinearEquiv.ofBijective (coordinates hf family hs u) (hu s hs)).symm).finrank_eq
    simpa only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] using e
  subst m
  let W := V ⊓ B
  let h : W ≤ V := inf_le_left
  let g : W ≤ B := inf_le_right
  let q := fun i => imageCode hf (u (.inl i))
  let z := fun t (ht : t ∈ W) => y t (g ht)
  have hz (t) (ht : t ∈ W) (x) : ZReg (productsOfCurve family) t x ↔
      ∀ᶠ r in 𝓝 t, ∀ hr : r ∈ W, z r hr (x r) = z t ht (x t) := by
    rw [hy t (g ht) x]
    constructor
    · exact fun e => e.mono fun _ he hr => he (g hr)
    · intro e
      filter_upwards [e,W.isOpen.eventually_mem ht] with r er hr
      exact fun _ => er hr
  let b := quotientTrivialization hf family surj dim h q hq
  have hb := quotientTrivialization_frame hf family surj dim h q hq
  refine ⟨W,k,⟨hs,hs'⟩,⟨?_⟩⟩
  exact {
    z := z
    v := fun t ht => flatTrivialization E (z t ht)
    b := b
    z_reg := hz
    v_reg := flatTrivialization_frame E family z hz
    b_reg := hb
    integral_eq := fun t ht => flat_integer_entries E (z t ht)
    M := integralMatrix hf family z b
    hol_M := integralMatrix_hol hf family z hz b hb
    p_eq := integralMatrix_germ hf family z hz b hb
    real_M := fun t ht => integralMatrix_real hf family surj dim h q hq a ha z t ht }

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
