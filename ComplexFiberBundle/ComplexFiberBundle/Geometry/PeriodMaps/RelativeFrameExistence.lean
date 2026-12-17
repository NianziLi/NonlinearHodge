import ComplexFiberBundle.Geometry.PeriodMaps.RelativeLocalDivision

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
open CechEstimate Equations

variable {I D E X S : Type} [Fintype I] [TopologicalSpace X] [TopologicalSpace S]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {f : X → S} {s : S} {U : Opens X}

open NonlinearHodge.PaperGeometry
namespace MovingData
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  {W : CoverDolbeault.OpenCover X X}
  (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
  (hk : k.InverseHolomorphic)
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S} {p : Code (oxCoeff D X) (preOpen hf.continuous V)}
  {q : I → Code (oxCoeff D X) (preOpen hf.continuous V)}

def imageCode (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    Code (oxCoeff D X) (preOpen hf.continuous V) :=
  (analyticToOx E D hf).mapCode ((flatToInv E hf.continuous).mapCode a)

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem frame_trim {B : Opens S} (h : B ≤ V) {t : S} (ht : t ∈ B)
    (q : I → Code (oxCoeff D X) (preOpen hf.continuous V)) :
    frame k hk (fun i => trim (show preOpen hf.continuous B ≤ preOpen hf.continuous V
      from fun _ hx => h hx) (q i)) t = frame k hk q t := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
  have hm (y : CurveFiber f t) : y.val ∈ preOpen hf.continuous B := by
    change f y.val ∈ B
    rw [y.property]
    exact ht
  have hm' (y : CurveFiber f t) : y.val ∈ preOpen hf.continuous V := h (hm y)
  apply LinearMap.ext
  intro a
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (a i • ·)
  apply cls_ext
  intro x y
  rw [restriction_rep k hk t hm,restriction_rep k hk t hm']
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem center_frame (family : SmoothProjectiveCurves f) (s : S) :
    ∃ (V : Opens S) (n : ℕ) (a : Fin n → Code (complexCoeff X) (preOpen hf.continuous V)),
      s ∈ V ∧ Function.Bijective (frame k hk (fun i => imageCode hf (a i)) s) := by
  obtain ⟨hc,_,b,hb⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
  let _ : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f s) :=
    k.fiber_isManifold_of_inverseHolomorphic s hk
  obtain ⟨p,B,hp⟩ := exists_flat_basis (CurveFiber f s)
  let V : Opens S := ⟨b.U,b.openSet⟩
  let a := fun i => flatExtension hf.continuous b (p i)
  refine ⟨V,_,a,b.center,?_⟩
  have hm (y : CurveFiber f s) : y.val ∈ preOpen hf.continuous V := by
    change f y.val ∈ V
    rw [y.property]
    exact b.center
  have hi (i) : cls _ (restriction k hk s (imageCode hf (a i))) = B i := by
    rw [← hp i]
    change cls _ _ = cls _ ((complexToOx 1 _).mapCode (p i))
    apply cls_ext
    intro x y
    rw [restriction_rep k hk s hm]
    exact flatExtension_center hf.continuous b (p i) hb x y
  have he : ⇑(frame k hk (fun i => imageCode hf (a i)) s) = ⇑B.equivFun.symm := by
    funext c
    rw [Module.Basis.equivFun_symm_apply]
    change ∑ i, c i • cls _ (restriction k hk s (imageCode hf (a i))) = _
    simp only [hi]
  rw [he]
  exact B.equivFun.symm.bijective

variable (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (family : SmoothProjectiveCurves f)

include surj dim family in
theorem local_division (hs : s ∈ V) (p : Code (oxCoeff D X) (preOpen hf.continuous V))
    (hb : Function.Bijective (frame k hk q s)) :
    ∃ (B : Opens S) (c : I → S → ℂ) (r : Code (oxCoeff D X) (preOpen hf.continuous B)),
      s ∈ B ∧ B ≤ V ∧
      (∀ t ∈ B, Function.Bijective (frame k hk q t)) ∧
      (∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (c i) B) ∧
      (∀ x y, r.rep x y = p.rep x y + ∑ i, c i (f y) * (q i).rep x y) ∧
      clQ (unrestricted (oxCoeff D X) (preOpen hf.continuous B) 0) = clQ r := by
  have hm (y : CurveFiber f s) : y.val ∈ preOpen hf.continuous V := by
    change f y.val ∈ V
    rw [y.property]
    exact hs
  obtain ⟨m⟩ := MovingData.choose hf surj dim family s hm p q
  exact m.divide k hk hf family hs hb

include surj dim family in
theorem neighborhood_frame (s : S) :
    ∃ (V : Opens S) (n : ℕ) (a : Fin n → Code (complexCoeff X) (preOpen hf.continuous V)),
      s ∈ V ∧ ∀ t ∈ V, Function.Bijective (frame k hk (fun i => imageCode hf (a i)) t) := by
  obtain ⟨V,n,a,hs,hb⟩ := center_frame k hk hf family s
  obtain ⟨B,_,_,hs',hB,hb',_⟩ :=
    local_division k hk hf surj dim family hs (unrestricted _ _ 0) hb
  have hi : preOpen hf.continuous B ≤ preOpen hf.continuous V := fun _ hx => hB hx
  refine ⟨B,n,fun i => trim hi (a i),hs',?_⟩
  intro t ht
  change Function.Bijective (frame k hk (fun i => trim hi (imageCode hf (a i))) t)
  rw [frame_trim k hk hf hB ht]
  exact hb' t ht

end MovingData
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
