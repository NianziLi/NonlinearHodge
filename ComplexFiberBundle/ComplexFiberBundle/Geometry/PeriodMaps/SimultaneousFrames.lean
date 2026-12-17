import ComplexFiberBundle.Geometry.PeriodMaps.LiftFiberFrames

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

theorem paired_basis (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C]
    [IsManifold 𝓘(ℂ,Coord 1) ∞ C] [CompactSpace C] [T2Space C] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (HolOne 1 C))
        (w : Module.Basis (Fin n ⊕ Fin n) ℂ (TopOne C)),
      (∀ i, projection 1 C (w (.inl i)) = b i) ∧
      (∀ i, projection 1 C (w (.inr i)) = 0) := by
  let _ : MeasurableSpace C := borel C
  let _ : BorelSpace C := ⟨rfl⟩
  obtain ⟨om,ho⟩ := curve_kahler C
  let _ := finite_hol ho
  let b := Module.finBasis ℂ (HolOne 1 C)
  let e := doubled ho
  have h (x : HolOne 1 C × HolOne 1 C) : projection 1 C (e.symm x) = x.1 :=
    congrArg Prod.fst (e.apply_symm_apply x)
  refine ⟨_,b,(b.prod b).map e.symm,?_,?_⟩
  · intro i
    rw [Module.Basis.map_apply,h]
    simp
  · intro i
    rw [Module.Basis.map_apply,h]
    simp

def coordinates (hs : s ∈ V)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V)) :
    (I → AnalyticStalk E s) →ₗ[AnalyticStalk E s] holomorphic E (productsOfCurve family) s :=
  combineSection fun i => flatCodeGerm hf family hs (a i)

theorem extension_basis [FiniteDimensional ℂ (TopOne (CurveFiber f s))]
    (b : FamilyChart f s (CurveFiber f s)) (w : Module.Basis I ℂ (TopOne (CurveFiber f s)))
    (p : I → Code (complexCoeff (CurveFiber f s)) ⊤) (hp : ∀ i, cls _ (p i) = w i)
    (t : S) (ht : t ∈ b.U) :
    Function.Bijective (coordinates hf family (V := ⟨b.U,b.openSet⟩) ht
      (fun i => flatExtension hf.continuous b (p i))) := by
  let e := transport (fiberTransport b ht).symm
  let _ : FiniteDimensional ℂ (TopOne (CurveFiber f t)) := e.finiteDimensional
  let a := fun i => flatExtension hf.continuous b (p i)
  let v := fun i => flatCodeGerm hf family (V := ⟨b.U,b.openSet⟩) ht (a i)
  let ev := specialization E (productsOfCurve family) t
  have he : ∀ i, ev (v i) = (w.map e) i := by
    intro i
    rw [Module.Basis.map_apply,← hp]
    exact flatClass_fiber hf.continuous b ht (cls _ (p i))
  have ha : (fun c : I → ℂ => ∑ i, c i • ev (v i)) = ⇑(w.map e).equivFun.symm := by
    funext c
    rw [Module.Basis.equivFun_symm_apply]
    simp only [he]
  apply lift_frame ev v (fun _ => analytic_unit) _ (free_bound E family t)
  rw [ha]
  exact (w.map e).equivFun.symm.bijective

open NonlinearHodge.PaperGeometry
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  {W : CoverDolbeault.OpenCover X X}
  (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
  (hk : k.InverseHolomorphic)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

include surj dim hk in
theorem simultaneous (s : S) :
    letI : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
    ∃ (V B : Opens S) (n : ℕ)
        (a : (Fin n ⊕ Fin n) → Code (complexCoeff X) (preOpen hf.continuous V)),
      ∃ hs : s ∈ V, s ∈ B ∧ B ≤ V ∧ (∀ t, ∀ ht : t ∈ V, Function.Bijective (coordinates hf family ht a)) ∧
      (∀ t ∈ B, Function.Bijective (frame k hk (fun i => imageCode hf (a (.inl i))) t)) ∧
      ∀ i, projection 1 (CurveFiber f s)
        (cls _ (flatRestrictCode hf.continuous (V := V)
          hs (a (.inr i)))) = 0 := by
  obtain ⟨hc,_,b,hb⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
  let _ : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f s) :=
    k.fiber_isManifold_of_inverseHolomorphic s hk
  let _ := (curve_cohomology (C := CurveFiber f s)).2.1
  obtain ⟨n,B,w,hw,hw'⟩ := paired_basis (CurveFiber f s)
  choose p hp using fun i => exists_code _ (w i)
  let V : Opens S := ⟨b.U,b.openSet⟩
  let a := fun i => flatExtension hf.continuous b (p i)
  let q := fun i => imageCode hf (a (Sum.inl i))
  have hm (x : CurveFiber f s) : x.val ∈ preOpen hf.continuous V := by
    change f x.val ∈ V
    rw [x.property]
    exact b.center
  have hi (i) : cls _ (restriction k hk s (q i)) = B i := by
    rw [← hw,← hp]
    change cls _ _ = cls _ ((complexToOx 1 _).mapCode (p (Sum.inl i)))
    apply cls_ext
    intro x y
    rw [restriction_rep k hk s hm]
    exact flatExtension_center hf.continuous b _ hb x y
  have hq : Function.Bijective (frame k hk q s) := by
    have he : ⇑(frame k hk q s) = ⇑B.equivFun.symm := by
      funext c
      rw [Module.Basis.equivFun_symm_apply]
      change (∑ i, c i • cls _ (restriction k hk s (q i))) = _
      simp only [hi]
    rw [he]
    exact B.equivFun.symm.bijective
  obtain ⟨U,_,_,hs,hu,hq',_⟩ :=
    local_division k hk hf surj dim family (V := V) b.center (unrestricted _ _ 0) hq
  refine ⟨V,U,n,a,b.center,hs,hu,extension_basis hf family b w p hp,hq',?_⟩
  intro i
  rw [← hw',← hp]
  exact congrArg (projection 1 _) (flatClass_center hf.continuous b hb (cls _ (p (Sum.inr i))))

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
