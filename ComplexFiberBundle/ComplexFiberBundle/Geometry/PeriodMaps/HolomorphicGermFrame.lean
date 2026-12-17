import ComplexFiberBundle.Geometry.PeriodMaps.RelativeFrameExistence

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

open LocalSheaf
omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem code_trim {B : Opens S} (h : B ≤ V) (hs : s ∈ B)
    (p : Code (oxCoeff D X) (preOpen hf.continuous V)) :
    codeGerm hf hs (trim (pre_le hf.continuous h) p) = codeGerm hf (h hs) p := by
  have hp (U : Opens S) (hu : s ∈ U) (a : Code (oxCoeff D X) (preOpen hf.continuous U)) :
      oxGerm.Has (codeGerm hf hu a) a.rep := ⟨U,hu,a,rfl,rfl⟩
  exact (hp _ _ _).eq (hp _ _ _) rfl

def germFrame (hs : s ∈ V) (q : I → Code (oxCoeff D X) (preOpen hf.continuous V)) :
    (I → AnalyticStalk E s) →ₗ[AnalyticStalk E s] oxGerm E D hf s where
  toFun a := ∑ i, a i • codeGerm hf hs (q i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,
    RingHom.id_apply]

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem germFrame_value (hs : s ∈ V) (q : I → Code (oxCoeff D X) (preOpen hf.continuous V))
    (a : I → AnalyticStalk E s) :
    letI : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
    fiberRestriction hf (incl k hk s) (germFrame hf hs q a) =
      frame k hk q s (fun i => analyticValue E s (a i)) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
  have hm : ∀ y : CurveFiber f s, y.val ∈ preOpen hf.continuous V :=
    image_in_preOpen hf (fun x : CurveFiber f s => x.property) hs
  change fiberRestriction hf (incl k hk s) (∑ i, a i • codeGerm hf hs (q i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smulₛₗ]
  apply congrArg (analyticValue E s (a i) • ·)
  change restrictOne (incl k hk s) hm (clQ (q i)) =
    cls _ (restriction k hk s (q i))
  simp only [restriction,dite_eq_left hm]
  rfl

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem regular_sum (a : I → ∀ t, AnalyticStalk E t) (ha : ∀ i, OReg E s (a i))
    (x : I → ∀ t, oxGerm E D hf t) (hx : ∀ i, oxReg E D hf s (x i)) :
    oxReg E D hf s (fun t => ∑ i, a i t • x i t) := by
  classical
  suffices h : ∀ A : Finset I, oxReg E D hf s (fun t => ∑ i ∈ A, a i t • x i t) from
    h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (module_ox E D hf).zero s
  | @insert i A hi h =>
    simp only [Finset.sum_insert hi]
    exact (module_ox E D hf).add s _ _ ((module_ox E D hf).smul s _ _ (ha i) (hx i)) h

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem germFrame_injective (hs : s ∈ V)
    (hb : ∀ t ∈ V, Function.Injective (frame k hk q t)) :
    Function.Injective (germFrame hf hs q) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro a he
  choose b hreg hval using fun i => (good_O E).full s (a i)
  let x : I → ∀ t, oxGerm E D hf t := fun i t =>
    if ht : t ∈ V then codeGerm hf ht (q i) else 0
  have hx (i : I) (t : S) (ht : t ∈ V) : x i t = codeGerm hf ht (q i) :=
    dite_eq_left ht
  have hxr (i : I) : oxReg E D hf s (x i) := ⟨V,hs,clQ (q i),hx i⟩
  have hz : ∑ i, b i s • x i s = 0 := by
    rw [show (∑ i, b i s • x i s) = germFrame hf hs q a from
      Finset.sum_congr rfl (fun i _ => congrArg₂ (· • ·) (hval i) (hx i s hs))]
    exact he
  have hz' := (good_ox E D hf).separated (regular_sum hf b hreg x hxr)
    ((module_ox E D hf).zero s) hz
  have hu : ∀ᶠ t in 𝓝 s, ∀ i, analyticValue E t (b i t) = 0 := by
    filter_upwards [V.isOpen.eventually_mem hs,hz'] with t ht h
    have he' : germFrame hf ht q (fun i => b i t) = 0 := by
      apply Eq.trans _ h
      exact Finset.sum_congr rfl fun i _ => congrArg (b i t • ·) (hx i t ht).symm
    let _ : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
    have H := germFrame_value k hk hf ht q (fun i => b i t)
    rw [he',map_zero] at H
    exact fun i => congrFun (hb t ht (H.symm.trans (map_zero _).symm)) i
  funext i
  obtain ⟨u,h⟩ := hreg i
  have hh : ∀ᶠ t in 𝓝 s, (b i t).val = ↑u := h
  rw [← hval i]
  apply Subtype.ext
  change (b i s).val = ↑(0 : S → ℂ)
  rw [hh.self_of_nhds]
  apply Germ.coe_eq.mpr
  filter_upwards [hu,hh] with t ht ht'
  exact (analyticValue_rep ht').symm.trans (ht i)

variable (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (family : SmoothProjectiveCurves f)

include surj dim family in
theorem germFrame_surjective (hs : s ∈ V)
    (hb : Function.Bijective (frame k hk q s)) :
    Function.Surjective (germFrame hf hs q) := by
  intro y
  obtain ⟨_,U,hu,p,hp,_⟩ := oxGerm.has y
  have hy : y = codeGerm hf hu p := hp
  let A := U ⊓ V
  have ha : s ∈ A := ⟨hu,hs⟩
  have h₁ : A ≤ U := inf_le_left
  have h₂ : A ≤ V := inf_le_right
  let p' := trim (pre_le hf.continuous h₁) p
  let q' := fun i => trim (pre_le hf.continuous h₂) (q i)
  have hb' : Function.Bijective (frame k hk q' s) := by
    unfold q'
    rw [frame_trim k hk hf h₂ ha]
    exact hb
  obtain ⟨B,c,r,ht,hB,_,hc,hr,hz⟩ :=
    local_division k hk hf surj dim family ha p' hb'
  let a := fun i => analyticSectionValue (hc i) ht
  have hx : codeGerm hf ht r = y + germFrame hf hs q a := by
    have h := germ_add_sum hf ht
      (fun i => trim (pre_le hf.continuous hB) (q' i))
      (trim (pre_le hf.continuous hB) p') r c hc hr
    rw [h]
    apply congrArg₂ (· + ·)
    · exact (code_trim hf hB ht p').trans ((code_trim hf h₁ ha p).trans hy.symm)
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (a i • ·)
        ((code_trim hf hB ht (q' i)).trans (code_trim hf h₂ ha (q i)))
  have h0 : codeGerm hf ht r = 0 :=
    (congrArg (fun z => openGerm hf.continuous _ B z ht) hz.symm).trans (ox_zero E D hf B ht).symm
  refine ⟨-a,?_⟩
  rw [map_neg]
  exact (eq_neg_iff_add_eq_zero.mpr (hx.symm.trans h0)).symm

include surj dim family in
/-- A common set of locally constant coefficient classes gives a basis
over every holomorphic local ring and a basis on each actual fiber. -/
theorem holomorphic_frames (s : S) :
    ∃ (V : Opens S) (n : ℕ) (a : Fin n → Code (complexCoeff X) (preOpen hf.continuous V)),
      s ∈ V ∧ ∀ t, ∀ ht : t ∈ V,
        Function.Bijective (frame k hk (fun i => imageCode hf (a i)) t) ∧
        Function.Bijective (germFrame hf ht (fun i => imageCode hf (a i))) := by
  obtain ⟨V,n,a,hs,hb⟩ := neighborhood_frame k hk hf surj dim family s
  exact ⟨V,n,a,hs,fun t ht => ⟨hb t ht,
    germFrame_injective k hk hf ht (fun t h => (hb t h).injective),
    germFrame_surjective k hk hf surj dim family ht (hb t ht)⟩⟩

def flatCodeGerm (hs : s ∈ V)
    (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    holomorphic E (productsOfCurve family) s :=
  openGerm hf.continuous _ V (clQ ((flatToInv E hf.continuous).mapCode a)) hs

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem flatCodeGerm_image (hs : s ∈ V)
    (a : Code (complexCoeff X) (preOpen hf.continuous V)) :
    analyticToOxLinear E D hf (productsOfCurve family) s (flatCodeGerm hf family hs a) =
      codeGerm hf hs (imageCode hf a) := rfl

include hk surj dim family in
theorem coefficient_surjective (s : S) :
    Function.Surjective (analyticToOxLinear E D hf (productsOfCurve family) s) := by
  obtain ⟨V,n,a,hs,h⟩ := holomorphic_frames k hk hf surj dim family s
  intro y
  obtain ⟨b,hb⟩ := (h s hs).2.surjective y
  refine ⟨∑ i, b i • flatCodeGerm hf family hs (a i),?_⟩
  rw [map_sum]
  simp only [map_smul,flatCodeGerm_image]
  exact hb

end MovingData
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
