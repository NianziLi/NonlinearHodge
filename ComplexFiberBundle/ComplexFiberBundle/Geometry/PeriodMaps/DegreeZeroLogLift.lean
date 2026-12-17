import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionOperator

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

open ScalarHiggs

variable {U : Opens S} (family : SmoothProjectiveCurves f)

/-- An additive cocycle exponentiating to the original transition
functions on a refinement, with the original frames retained. -/
structure RefinedLog (i : U ≤ V) (L : Line hf V) (a : Logarithms hf U) where
  r : a.I → L.I
  sub : ∀ j, a.patch j ≤ L.patch (r j)
  transition : ∀ j k z, z ∈ preOpen hf.continuous U → z ∈ a.patch j → z ∈ a.patch k →
    expUnit (a.val j k z) = L.val (r j) (r k) z

variable [RegularSpace X]

include family in
/-- The exponential lifting theorem at degree zero first gives equality
of line bundle classes after shrinking on the base. -/
theorem lift_class (L : Line hf V) (h : DegreeZero hf L) (s : V) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ (i : U ≤ V) (a : Logarithms hf U),
      Cech.cl (Cech.shrink (pre_le hf.continuous i) L) = Cech.cl (expTransitions D a) := by
  have he : degreeZeroAt D hf.continuous s.val
      (openGerm hf.continuous _ V (lineClasses D _ (Cech.cl L)) s.property) :=
    h s.val s.property
  obtain ⟨p,hp⟩ := (expGerm_range D family s.val _).mp he
  revert hp
  refine Quot.inductionOn p ?_
  intro p hp
  change (expCoeff D X).mapGerm hf.continuous s.val
    (openGerm hf.continuous _ p.dom p.cls p.mem) = _ at hp
  rw [MapsCoeff.mapGerm_open] at hp
  obtain ⟨U,hu,j,i,k⟩ := (openGerms_equal hf.continuous _ _ _ _).mp hp
  rw [MapsCoeff.mapHOne_res,lineClasses_res] at k
  obtain ⟨a,ha⟩ := (allCovers (oxCompare D)).surjective (resH (pre_le hf.continuous j) p.cls)
  rw [← ha] at k
  refine ⟨U,hu,i,?_⟩
  revert k
  refine Quot.inductionOn a ?_
  intro a k
  refine ⟨a,(lineClasses D _).injective ?_⟩
  exact k.symm.trans (expTransitions_class D a)

omit [RegularSpace X] in
theorem compare_frames (L M : Line hf V) (e : Cech.cl L = Cech.cl M) :
    ∃ b : X → UnitValue, ∀ i j z, z ∈ preOpen hf.continuous V →
      z ∈ L.patch i → z ∈ M.patch j →
      freeLift M j - freeLift L i - b ∈ unitCoeff D X z := by
  have eq := congrArg (GeometricLeray.comparison (unitCompare D)) e
  let p := GeometricLeray.encode (unitCompare D) L (freeLift L) (freeLift_diff L)
  let q := GeometricLeray.encode (unitCompare D) M (freeLift M) (freeLift_diff M)
  obtain ⟨b,hb⟩ := (eq_classes p q).mp eq
  refine ⟨b,?_⟩
  intro i j z hz hi hj
  have h : selected M (freeLift M) z - selected L (freeLift L) z - b ∈ unitCoeff D X z := hb z hz
  convert (unitCoeff D X z).add_mem
    ((unitCoeff D X z).sub_mem h
      (primitive_on_patch (unitCompare D) M (freeLift M) (freeLift_diff M) j z hz hj))
    (primitive_on_patch (unitCompare D) L (freeLift L) (freeLift_diff L) i z hz hi) using 1
  abel

include family in
/-- Use local logarithms of the isomorphism of frames to lift the
original transition functions themselves, without changing the local
connection forms. -/
theorem refined_log (L : Line hf V) (h : DegreeZero hf L) (s : V) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ (i : U ≤ V) (a : Logarithms hf U),
      Nonempty (RefinedLog hf i L a) := by
  classical
  obtain ⟨U,hu,i,a,e⟩ := lift_class hf family L h s
  let M := Cech.shrink (pre_le hf.continuous i) L
  let N := expTransitions D a
  let W := preOpen hf.continuous U
  obtain ⟨b,hb⟩ := compare_frames hf M N e
  let r (z : W) := pick M z.val z.property
  let k (z : W) := pick N z.val z.property
  have hr (z : W) : z.val ∈ M.patch (r z) := pick_mem M z.val z.property
  have hk (z : W) : z.val ∈ N.patch (k z) := pick_mem N z.val z.property
  have loc (z : W) : ∃ (g : X → ℂ) (B : Opens X), z.val ∈ B ∧
      B ≤ M.patch (r z) ∧ B ≤ N.patch (k z) ∧
      (∀ y ∈ B, g ∈ oxCoeff D X y) ∧
      ∀ y, expUnit (g y) = freeLift N (k z) y - freeLift M (r z) y - b y := by
    obtain ⟨g,hg,eg⟩ := hb _ _ z.val z.property (hr z) (hk z)
    have h' : ∀ᶠ y in 𝓝 z.val, g ∈ oxCoeff D X y :=
      (show ∀ᶠ y in 𝓝 z.val, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ g y from hg).eventually_nhds
    obtain ⟨B,hB,ho,hm⟩ := mem_nhds_iff.mp (h'.and
      (((M.patch (r z)).isOpen.eventually_mem (hr z)).and
        ((N.patch (k z)).isOpen.eventually_mem (hk z))))
    exact ⟨g,⟨B,ho⟩,hm,fun _ h => (hB h).2.1,fun _ h => (hB h).2.2,
      fun _ h => (hB h).1,fun y => congrFun eg y⟩
  choose g B hB hM hN hg eg using loc
  let A : Logarithms hf U :=
    { I := W
      patch := B
      cover := fun z hz => ⟨⟨z,hz⟩,hB ⟨z,hz⟩⟩
      val j l := a.val (k j) (k l) - (g l - g j)
      reg j l z hz hj hl := (oxCoeff D X z).sub_mem (a.reg _ _ z hz (hN _ hj) (hN _ hl))
        ((oxCoeff D X z).sub_mem (hg l z hl) (hg j z hj))
      cycle := by
        intro j l m z hz hj hl hm
        have h₁ := a.cycle (k j) (k l) (k m) z hz (hN _ hj) (hN _ hl) (hN _ hm)
        simp only [Pi.sub_apply,← h₁]
        abel }
  refine ⟨U,hu,i,A,⟨⟨r,hM,?_⟩⟩⟩
  intro j l z hz hj hl
  change expUnit (a.val (k j) (k l) z - (g l z - g j z)) = M.val (r j) (r l) z
  rw [map_sub,map_sub,eg,eg]
  change N.val (k j) (k l) z - _ = M.val (r j) (r l) z
  rw [← freeLift_diff N _ _ z hz (hN _ hj) (hN _ hl),
    ← freeLift_diff M _ _ z hz (hM _ hj) (hM _ hl)]
  abel

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
