import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionInverse

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a a' : Logarithms hf V} {α : LocalForms hf a}
    {α' : LocalForms hf a'} {c c' : BasicCocycle hf V}

variable (family : SmoothProjectiveCurves f)

def scaledLog (ht : Parameter E V t) (a : Logarithms hf V) : Logarithms hf V where
  I := a.I
  patch := a.patch
  cover := a.cover
  val i j := (t ∘ f) * a.val i j
  reg i j z hz hi hj := mul_mem (param_mem hf ht hz) (a.reg i j z hz hi hj)
  cycle i j k z hz hi hj hk := by
    simp only [Pi.mul_apply,← mul_add,a.cycle i j k z hz hi hj hk]

theorem scaled_comparison (ht : Parameter E V t) (a : Logarithms hf V) :
    let u := GeometricLeray.encode (oxCompare D) a (freeLift a) (freeLift_diff a)
    GeometricLeray.comparison (oxCompare D) (Cech.cl (scaledLog hf ht a)) =
      clQ (oxGerm.mixCode hf t (fun _ => 0) ht (parameter_const E V 0) u u) := by
  intro u
  have h : Splits (scaledLog hf ht a) (fun i => (t ∘ f) * freeLift a i) := by
    intro i j z hz hi hj
    change t (f z) * freeLift a j z - t (f z) * freeLift a i z = t (f z) * a.val i j z
    rw [← mul_sub,freeLift_diff a i j z hz hi hj]
  rw [comparison_rep _ _ _ h]
  apply Quot.sound
  refine ⟨0,?_⟩
  intro z hz
  change mixFn f t (fun _ => (0:ℂ)) (selected a (freeLift a) z) (selected a (freeLift a) z) -
    selected (scaledLog hf ht a) (fun i => (t ∘ f) * freeLift a i) z - 0 ∈ oxCoeff D X z
  rw [selected_on _ _ z hz, selected_on _ _ z hz]
  have e : pick (scaledLog hf ht a) z hz = pick a z hz := rfl
  rw [e]
  have h' (v : X → ℂ) : mixFn f t (fun _ => 0) v v = (t ∘ f) * v := by
    funext y
    simp [mixFn]
  rw [h',sub_self,sub_zero]
  exact (oxCoeff D X z).zero_mem

theorem scaled_germ (ht : Parameter E V t) (a : Logarithms hf V) (s : V) :
    openGerm hf.continuous _ V
        (GeometricLeray.comparison (oxCompare D) (Cech.cl (scaledLog hf ht a))) s.property =
      (⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • (lineClass hf a).val s := by
  let u := GeometricLeray.encode (oxCompare D) a (freeLift a) (freeLift_diff a)
  let v := oxGerm.mixCode hf t (fun _ => 0) ht (parameter_const E V 0) u u
  let L := lineClass hf a
  have hL : L.val s = openGerm hf.continuous _ V (clQ u) s.property :=
    congrArg (fun l => l.val s) ((oxSections E D hf V).apply_symm_apply
      (continuousEta hf.continuous (oxCoeff D X) V (clQ u)))
  rw [scaled_comparison hf ht a,
    ← add_zero ((⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • (lineClass hf a).val s),
    ← zero_smul (AnalyticStalk E s.val) (L.val s)]
  apply oxGerm.Comb.value
  exact ⟨V,s.property,t,fun _ => 0,ht,parameter_const E V 0,u,u,v,
    rfl,rfl,hL,hL,rfl,fun _ => rfl⟩

abbrev logRes {U : Opens S} (i : U ≤ V) (a : Logarithms hf V) : Logarithms hf U :=
  Cech.shrink (pre_le hf.continuous i) a

abbrev flatRes {U : Opens S} (i : U ≤ V) (c : BasicCocycle hf V) : BasicCocycle hf U :=
  Cech.shrink (pre_le hf.continuous i) c

theorem incidence_local (ht : Parameter E V t) (s : V)
    (e : (hodgeLinear D E family hf V (flatClass hf family c)).val s =
      (⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • (lineClass hf a).val s) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ i : U ≤ V,
      Incidence hf (V := U) (t := t) (fun _ h => ht _ (i h)) (flatRes hf i c) (logRes hf i a) := by
  let K := invCoeff_germs f (analyticCoordinates E)
  let C := GeometricLeray.comparison K (Cech.cl c)
  have he : (hodgeLinear D E family hf V (flatClass hf family c)).val s =
      openGerm hf.continuous _ V ((analyticToOx E D hf).mapHOne _ C) s.property := by
    have h : (analyticToOx E D hf).mapSections hf.continuous V
        (flatEquiv E family V (flatClass hf family c)) =
        continuousEta hf.continuous _ V ((analyticToOx E D hf).mapHOne _ C) := by
      rw [flatClass,Equiv.apply_symm_apply, MapsCoeff.mapSections_eta]
    exact congrArg (fun l => l.val s) h
  rw [he,← scaled_germ hf ht a s] at e
  obtain ⟨U,hu,i,j,h⟩ := (openGerms_equal hf.continuous _ _ _ _).mp e
  refine ⟨U,hu,i,?_⟩
  have ht' : Parameter E U t := fun _ h => ht _ (i h)
  unfold C at h
  rw [MapsCoeff.mapHOne_res,comparison_res,comparison_res] at h
  exact h.trans (scaled_comparison hf ht' (logRes hf i a))

abbrev cutFlat {U : Opens S} (i : U ≤ V) (x : flatModule E family V) : flatModule E family U :=
  LocalSheaf.restrict i (show flatSections E family V from x)

abbrev cutLine {U : Opens S} (i : U ≤ V) (b : oxModule D E hf V) : oxModule D E hf U :=
  LocalSheaf.restrict i (show Sections (oxReg E D hf) V from b)

theorem flatClass_res {U : Opens S} (i : U ≤ V) (c : BasicCocycle hf V) :
    flatClass hf family (flatRes hf i c) = cutFlat family i (flatClass hf family c) := by
  apply (flatEquiv E family U).injective
  change _ = continuousRes hf.continuous i (flatEquiv E family V (flatClass hf family c))
  rw [flatClass,flatClass,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    continuousRes_eta,comparison_res]
  rfl

theorem lineClass_res {U : Opens S} (i : U ≤ V) (a : Logarithms hf V) :
    lineClass hf (logRes hf i a) = cutLine hf i (lineClass hf a) := by
  apply (oxSections E D hf U).injective
  change _ = continuousRes hf.continuous i (oxSections E D hf V (lineClass hf a))
  rw [lineClass,lineClass,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    continuousRes_eta,comparison_res]
  rfl

theorem sections_cocycles (x : flatModule E family V) (b : oxModule D E hf V) (s : V) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ (i : U ≤ V) (c : BasicCocycle hf U) (a : Logarithms hf U),
      flatClass hf family c = cutFlat family i x ∧ lineClass hf a = cutLine hf i b := by
  obtain ⟨W,hw,j,u,h⟩ :=
    locally_continuousEta hf.continuous V (flatEquiv E family V x) s
  obtain ⟨U,hu,i,v,k⟩ := locally_continuousEta hf.continuous W
    (continuousRes hf.continuous j (oxSections E D hf V b)) ⟨s.val,hw⟩
  obtain ⟨c,rfl⟩ := (allCovers (invCoeff_germs f (analyticCoordinates E))).surjective u
  obtain ⟨a,rfl⟩ := (allCovers (oxCompare D)).surjective v
  revert h k
  refine Quot.inductionOn c ?_
  intro c
  refine Quot.inductionOn a ?_
  intro a h k
  have h' : flatClass hf family c = cutFlat family j x := by
    apply (flatEquiv E family W).injective
    rw [flatClass,Equiv.apply_symm_apply]
    exact h.symm
  refine ⟨U,hu,i.trans j,flatRes hf i c,a,?_,?_⟩
  · rw [flatClass_res,h']
    rfl
  · apply (oxSections E D hf U).injective
    rw [lineClass,Equiv.apply_symm_apply]
    exact k.symm

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

/-- Every holomorphic incidence pair is locally obtained from genuine
rank-one connection forms. The ambient flat and additive classes
are prescribed as sections, not just as their fiber values. -/
theorem local_realize (ht : Parameter E V t) (x : flatModule E family V)
    (b : oxModule D E hf V) (s : V)
    (e : (hodgeLinear D E family hf V x).val s =
      (⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • b.val s) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ (i : U ≤ V) (c : BasicCocycle hf U)
      (a : Logarithms hf U) (α : LocalForms hf a), Compatible hf t a α ∧
      Nonempty (Resolves hf t a α c) ∧
      flatClass hf family c = cutFlat family i x ∧ lineClass hf a = cutLine hf i b := by
  obtain ⟨W,hw,j,c,a,hc,ha⟩ := sections_cocycles hf family x b s
  have ht' : Parameter E W t := fun _ h => ht _ (j h)
  let y : W := ⟨s.val,hw⟩
  have he : (hodgeLinear D E family hf W (flatClass hf family c)).val y =
      (⟨↑t,ht' _ y.property⟩ : AnalyticStalk E y.val) • (lineClass hf a).val y := by
    rw [hc,ha]
    exact e
  obtain ⟨U,hu,i,h⟩ := incidence_local hf family ht' y he
  obtain ⟨α,hα,hp⟩ := realize hf (t := t) (V := U) (fun _ h => ht' _ (i h)) h
  refine ⟨U,hu,i.trans j,_,_,α,hα,hp,?_,?_⟩
  · rw [← flatClass_eq hf family (refineFlat_class hf _ _),flatClass_res,hc]
    rfl
  · rw [lineClass_res,ha]
    rfl

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
