import ComplexFiberBundle.Geometry.PeriodMaps.KernelSectionFrames
import ComplexFiberBundle.Geometry.PeriodMaps.EvaluationOfPeriods

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

open MovingData
variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {s : S} {V : Opens S} [Fintype I]

theorem flatCodeGerm_trim {B : Opens S} (h : B ≤ V) (hs : s ∈ B)
    (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    flatCodeGerm hf family hs (trim (pre_le hf.continuous h) a) =
      flatCodeGerm hf family (h hs) a := by
  apply (openGerms_equal hf.continuous _ _ _ _).mpr
  exact ⟨B,hs,le_rfl,h,rfl⟩

theorem coordinates_trim {B : Opens S} (h : B ≤ V) (hs : s ∈ B)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V)) :
    coordinates hf family hs (fun i => trim (pre_le hf.continuous h) (a i)) =
      coordinates hf family (h hs) a := by
  apply LinearMap.ext
  intro b
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (b i • ·) (flatCodeGerm_trim hf family h hs (a i))

open NonlinearHodge.PaperGeometry
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  {W : CoverDolbeault.OpenCover X X}
  (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
  (hk : k.InverseHolomorphic)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


include surj dim hk in
theorem common_frame (s : S) :
    ∃ (V : Opens S) (n : ℕ)
        (a : (Fin n ⊕ Fin n) → Code (complexCoeff X) (preOpen hf.continuous V)),
      s ∈ V ∧ (∀ t, ∀ ht : t ∈ V, Function.Bijective (coordinates hf family ht a)) ∧
      (∀ t ∈ V, Function.Bijective (frame k hk (fun i => imageCode hf (a (.inl i))) t)) ∧
      (∀ t, ∀ ht : t ∈ V, Function.Bijective
        (germFrame hf ht (fun i => imageCode hf (a (.inl i))))) := by
  obtain ⟨V,B,n,a,_,hs,h,ha,hb,_⟩ := simultaneous hf family k hk surj dim s
  let b := fun i => trim (pre_le hf.continuous h) (a i)
  have hm (t) (ht : t ∈ B) : Function.Bijective
      (frame k hk (fun i => imageCode hf (b (.inl i))) t) := by
    have H := hb t ht
    rw [← frame_trim k hk hf h ht (fun i => imageCode hf (a (.inl i)))] at H
    exact H
  refine ⟨B,n,b,hs,fun t ht => ?_,hm,fun t ht => ?_⟩
  · unfold b
    rw [coordinates_trim]
    exact ha t (h ht)
  · exact ⟨germFrame_injective k hk hf ht (fun u hu => (hm u hu).injective),
      germFrame_surjective k hk hf surj dim family ht (hm t ht)⟩

/-- One neighborhood and one collection of flat classes displaying, on
**all** smaller opens, the three finite free modules in the sequence.
In the left module the coordinates of a period are the last coordinates
in the flat frame. The pointwise coordinate formula is
`kernelCoordinates_at`. -/
def LocalFrames (s : S) : Prop :=
  ∃ (V : Opens S) (n : ℕ) (a : (Fin n ⊕ Fin n) → Code (complexCoeff X)
      (preOpen hf.continuous V)), s ∈ V ∧
    (∀ t, ∀ ht : t ∈ V, Function.Bijective (coordinates hf family ht a)) ∧
    (∀ t, ∀ ht : t ∈ V, Function.Bijective
      (germFrame hf ht (fun i => imageCode hf (a (.inl i))))) ∧
    ∀ B : Opens S, ∀ h : B ≤ V, ∃ ha : Function.Bijective (onSource hf family h a),
      Function.Bijective (onOpen hf h (fun i => a (.inl i))) ∧
      Function.Bijective (kernelCoordinates hf family h a ha) ∧
      (∃ l : oxModule D E hf B →ₗ[(ring_O E).sectionRing B] flatModule E family B,
        Function.RightInverse l (hodgeLinear D E family hf B)) ∧
      ∀ u : flatModule E family B, u ∈ LinearMap.ker (hodgeLinear D E family hf B) ↔
        ∃! w : RelativeDifferential.Omega D E f (preOpen hf.continuous B),
          periods D E family hf surj dim B w = u

include surj dim hk in
theorem local_frames (s : S) : LocalFrames hf family surj dim s := by
  obtain ⟨V,n,a,hs,ha,_,hb⟩ := common_frame hf family k hk surj dim s
  refine ⟨V,n,a,hs,ha,hb,fun B h => ?_⟩
  have h₁ := onSource_bijective hf family h a ha
  have h₂ := onOpen_bijective hf h (fun i => a (.inl i)) hb
  exact ⟨h₁,h₂,kernelCoordinates_bijective hf family h a h₁ h₂,
    splitting hf family h _ h₂,periods_kernel_linear D E family hf surj dim B⟩

/-- The Hodge filtration on the constant-coefficient bundle. The criterion
uses actual `H¹(X_s, ℂ)` and the actual holomorphic coefficient map. -/
def FiberPeriods : Prop :=
  ∃ (W : CoverDolbeault.OpenCover X X)
    (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1)), k.InverseHolomorphic ∧
    ∀ s, letI : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
         ∀ u : TopOne (CurveFiber f s), projection 1 (CurveFiber f s) u = 0 ↔
           ∃ (U : Opens S) (hu : s ∈ U)
             (w : RelativeDifferential.Omega D E f (preOpen hf.continuous U)),
             evalFlat (E := E) family hu (periods D E family hf surj dim U w) = u

open NonlinearHodge.PaperGeometry.Submersion

include surj dim in
theorem holomorphic_hodge_bundles :
    (∀ s, LocalFrames hf family surj dim s) ∧ FiberPeriods hf family surj dim := by
  obtain ⟨W,k,hk⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hf.mdifferentiable (by simp)) surj (by simpa [Coord] using dim)
  exact ⟨local_frames hf family k hk surj dim,W,k,hk,
    fun _ u => image_at_iff hf family k hk surj dim u⟩

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
