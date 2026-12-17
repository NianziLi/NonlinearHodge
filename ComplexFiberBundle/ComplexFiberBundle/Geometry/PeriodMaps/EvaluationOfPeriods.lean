import ComplexFiberBundle.Geometry.PeriodMaps.FlatSectionFrames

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

def evalFlat (hs : s ∈ V) (x : flatModule E family V) : TopOne (CurveFiber f s) :=
  specialization E (productsOfCurve family) s
    ((((eta_iso E (productsOfCurve family)).onOpen V) x).val ⟨s,hs⟩)

theorem evalFlat_sub (hs : s ∈ V) (x y : flatModule E family V) :
    evalFlat (E := E) family hs (x - y) =
      evalFlat (E := E) family hs x - evalFlat (E := E) family hs y := by
  unfold evalFlat
  let e := (eta_iso E (productsOfCurve family)).onOpen V
  let a := specialization E (productsOfCurve family) s
  exact (congrArg (fun z : hSection E family V => a (z.val ⟨s,hs⟩))
    (map_sub e x y)).trans (map_sub a ((e x).val ⟨s,hs⟩) ((e y).val ⟨s,hs⟩))

theorem evalFlat_coordinates {U' : Opens S} (h : U' ≤ V) (hs : s ∈ U')
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (b : I → ↥((ring_O E).sectionRing U')) :
    evalFlat family hs (onSource hf family h a b) =
      ∑ i, analyticValue E s ((b i).val ⟨s,hs⟩) •
        cls _ (flatRestrictCode hf.continuous (h hs) (a i)) := by
  change specialization E (productsOfCurve family) s
    ((onHol hf family h a b).val ⟨s,hs⟩) = _
  rw [onHol_apply]
  change specialization E (productsOfCurve family) s
    (∑ i, (b i).val ⟨s,hs⟩ • flatCodeGerm hf family (h hs) (a i)) = _
  rw [map_sum]
  simp only [map_smulₛₗ,specialization_flat]

theorem evalFlat_lifted {U' : Opens S} (h : U' ≤ V) (hs : s ∈ U')
    (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    evalFlat family hs (lifted hf family h a) =
      cls _ (flatRestrictCode hf.continuous (h hs) a) := by
  unfold evalFlat lifted
  rw [LinearEquiv.apply_symm_apply]
  exact specialization_flat hf family _ _

theorem evalFlat_commutes [ChartedSpace (Coord 1) (CurveFiber f s)]
    (hin : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun x : CurveFiber f s => x.val))
    (hs : s ∈ V) (x : flatModule E family V) :
    fiberRestriction hf hin ((hodgeLinear D E family hf V x).val ⟨s,hs⟩) =
      projection 1 (CurveFiber f s) (evalFlat family hs x) :=
  specialization_commutes (productsOfCurve family) hf hin _

theorem source_image {U' : Opens S} (h : U' ≤ V)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (b : I → ↥((ring_O E).sectionRing U')) :
    hodgeLinear D E family hf U' (onSource hf family h a b) = onOpen hf h a b := by
  change hodgeLinear D E family hf U' (∑ i, b i • lifted hf family h (a i)) = _
  rw [map_sum]
  simp only [map_smul,lifted_image]
  rfl

open NonlinearHodge.PaperGeometry
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  {W : CoverDolbeault.OpenCover X X}
  (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
  (hk : k.InverseHolomorphic)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


include surj dim hk in
/-- Specialization of the period subbundle is the Hodge summand, on the
nose as a subspace of constant-coefficient cohomology. -/
theorem image_at_iff (u : TopOne (CurveFiber f s)) :
    letI : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
    projection 1 (CurveFiber f s) u = 0 ↔
      ∃ (U : Opens S) (hu : s ∈ U)
        (w : RelativeDifferential.Omega D E f (preOpen hf.continuous U)),
        evalFlat (E := E) family hu (periods D E family hf surj dim U w) = u := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
  constructor
  · intro h0
    obtain ⟨V,n,a,hs,hb⟩ := holomorphic_frames k hk hf surj dim family s
    obtain ⟨_,_,d,hd⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
    let B : Opens S := ⟨d.U,d.openSet⟩
    let U := V ⊓ B
    have h : U ≤ V := inf_le_left
    have h' : U ≤ B := inf_le_right
    have hu : s ∈ U := ⟨hs,d.center⟩
    obtain ⟨p,hp⟩ := exists_code _ u
    let x := lifted hf family h' (flatExtension hf.continuous d p)
    have hx : evalFlat family hu x = u := by
      rw [← hp]
      exact (evalFlat_lifted hf family h' hu _).trans
        (flatClass_center hf.continuous d hd (cls _ p))
    obtain ⟨c,hc⟩ := (onOpen_bijective hf h a (fun t ht =>
      (hb t ht).2)).surjective (hodgeLinear D E family hf U x)
    let v : ↥U := ⟨s,hu⟩
    have hv : (fun i => analyticValue E s ((c i).val v)) = 0 := by
      apply (hb s hs).1.injective
      rw [map_zero,← germFrame_value k hk hf hs _ (fun i => (c i).val v)]
      rw [← onOpen_apply hf h a c v,hc]
      exact (evalFlat_commutes hf family (incl k hk s) hu x).trans
        ((congrArg (projection 1 _) hx).trans h0)
    let y := onSource hf family h a c
    have hy : evalFlat family hu y = 0 := by
      unfold y
      rw [evalFlat_coordinates]
      exact Finset.sum_eq_zero fun i _ => (congrArg
        (· • cls _ (flatRestrictCode hf.continuous (h hu) (a i))) (congrFun hv i)).trans
          (zero_smul ℂ _)
    have hz : x - y ∈ LinearMap.ker (hodgeLinear D E family hf U) := by
      apply LinearMap.mem_ker.mpr
      exact (map_sub (hodgeLinear D E family hf U) x y).trans
        (sub_eq_zero.mpr (hc.symm.trans (source_image hf family h a c).symm))
    obtain ⟨w,hw,_⟩ := (periods_kernel_linear D E family hf surj dim U (x-y)).mp hz
    refine ⟨U,hu,w,?_⟩
    change (periods D E family hf surj dim U w : flatModule E family U) = x - y at hw
    rw [hw,evalFlat_sub,hx,hy,sub_zero]
  · rintro ⟨U,hu,w,rfl⟩
    let x : flatModule E family U := periods D E family hf surj dim U w
    have hx : hodgeLinear D E family hf U x = 0 := by
      apply LinearMap.mem_ker.mp
      apply (periods_kernel_linear D E family hf surj dim U x).mpr
      exact ⟨w,rfl,fun w' h => periods_injective D E family hf surj dim U h⟩
    rw [← evalFlat_commutes hf family (incl k hk s) hu x,hx]
    exact map_zero _

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
