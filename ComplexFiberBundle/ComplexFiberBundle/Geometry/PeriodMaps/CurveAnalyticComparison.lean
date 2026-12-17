import ComplexFiberBundle.Geometry.PeriodMaps.CurveAnalyticPull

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

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {k : ℕ} [TopologicalSpace (Point S k)] (V : Variation S E I k)
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
variable {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X}
  (q : PullSquare f h e g)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (family' : SmoothProjectiveCurves h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)
  (hc : AnalyticCartesian F D Z f h e g)
variable {hf family V} (m : Marking hf family V)
  (t : T) (i : I) (hi : g t ∈ (V.ch i).base.source)
variable [RegularSpace X] [RegularSpace Y]
open ScalarHiggs

include hf surj dim in
theorem picValue_full (s : S) (x : PicGerm D family s) :
    ∃ (W : Opens S) (hs : s ∈ W) (a : PicSections D family W),
      Torus.picValue (D := D) family a ⟨s,hs⟩ = x := by
  obtain ⟨W,hs,a,e⟩ := higgsValue_full hf family surj dim s (0,x)
  have e' := congrArg Prod.snd e
  exact ⟨W,hs,(decompose hf family surj dim W a).2,e'⟩

omit [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
theorem picValue_eq {U W : Opens S} (a : PicSections D family U) (b : PicSections D family W)
    (s : S) (hu : s ∈ U) (hw : s ∈ W) :
    Torus.picValue (D := D) family a ⟨s,hu⟩ = Torus.picValue (D := D) family b ⟨s,hw⟩ ↔
    ∃ (A : Opens S) (_ : s ∈ A) (i : A ≤ U) (j : A ≤ W),
      abSectionsWithRes family.continuous (degreeZeroGroup D family) i a =
      abSectionsWithRes family.continuous (degreeZeroGroup D family) j b := by
  constructor
  · intro e
    obtain ⟨L,h,ho,hs⟩ := mem_nhds_iff.mp
      (((U.isOpen.eventually_mem hu).and (W.isOpen.eventually_mem hw)).and
        (picValue_near (D := D) family a b s hu hw e))
    exact ⟨⟨L,ho⟩,hs,fun _ ht => (h ht).1.1,fun _ ht => (h ht).1.2,
      Subtype.ext (Subtype.ext (funext fun z => (h z.property).2 _ _))⟩
  · rintro ⟨A,ha,i,j,e⟩
    exact congrArg (fun x : PicSections D family A =>
      Torus.picValue (D := D) family x ⟨s,ha⟩) e

/-- The two comparisons on actual holomorphic map germs.
Every analytic germ is represented by a local section of the corresponding
moduli sheaf, and two such representatives are equal after shrinking.
The same maps work in every period chart, with coordinates prescribed by
the true Hodge bundles and the Čech exponential, and commute with precomposition. -/
def Represents (P : PicGerm Z family' t ≃ V.OrbitGerm (testMap F g t) (center F t))
    (H : HiggsGerm hh family' t ≃ V.ProductGerm (testMap F g t) (center F t)) : Prop :=
  (∀ y, ∃ (U : Opens T) (ht : t ∈ U) (x : PicSections Z family' U),
    P (Torus.picValue (D := Z) family' x ⟨t,ht⟩) = y) ∧
  (∀ (U W : Opens T) (x : PicSections Z family' U) (y : PicSections Z family' W)
      (hu : t ∈ U) (hw : t ∈ W),
    P (Torus.picValue (D := Z) family' x ⟨t,hu⟩) =
      P (Torus.picValue (D := Z) family' y ⟨t,hw⟩) ↔
    ∃ (A : Opens T) (_ : t ∈ A) (i : A ≤ U) (j : A ≤ W),
      abSectionsWithRes family'.continuous (degreeZeroGroup Z family') i x =
      abSectionsWithRes family'.continuous (degreeZeroGroup Z family') j y) ∧
  (∀ y, ∃ (U : Opens T) (ht : t ∈ U) (x : HiggsSections hh family' surj' dim' U),
    H (higgsValue hh family' surj' dim' x ⟨t,ht⟩) = y) ∧
  (∀ (U W : Opens T) (x : HiggsSections hh family' surj' dim' U)
      (y : HiggsSections hh family' surj' dim' W) (hu : t ∈ U) (hw : t ∈ W),
    H (higgsValue hh family' surj' dim' x ⟨t,hu⟩) =
      H (higgsValue hh family' surj' dim' y ⟨t,hw⟩) ↔
    ∃ (A : Opens T) (_ : t ∈ A) (i : A ≤ U) (j : A ≤ W),
      restrictHiggs hh family' surj' dim' i x = restrictHiggs hh family' surj' dim' j y) ∧
  ∀ (i : I) (hi : g t ∈ (V.ch i).base.source),
    Nonempty (TestFrame surj dim q hh he hg family' surj' dim' m t i hi) ∧
    (∀ r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi,
      (∀ x, P (Exp hh family' surj' dim' t x) = project hg m t i hi (r.linearB x)) ∧
      (∀ u, V.productGermEquiv (testMap F g t) (center F t) i (testMem t i hi F)
          (H u) = (r.linearF u.1,P u.2)) ∧
      (∀ (W : Opens T) (a : Torus.ASections hh family' surj' dim' W) (ht : t ∈ W),
        P (Torus.picValue (D := Z) family' (Torus.picIso hh family' surj' dim' W a) ⟨t,ht⟩) =
          r.torusEquiv (a.val ⟨t,ht⟩)) ∧
      (∀ (W : Opens T) (a : Torus.ProductSections hh family' surj' dim' W) (ht : t ∈ W),
        V.productGermEquiv (testMap F g t) (center F t) i (testMem t i hi F)
          (H (higgsValue hh family' surj' dim'
            (Torus.dolIso hh family' surj' dim' W a) ⟨t,ht⟩)) =
        (r.linearF (a.1.val ⟨t,ht⟩),r.torusEquiv (a.2.val ⟨t,ht⟩)))) ∧
    Nonempty (SourceAtlas surj dim m (g t) i hi) ∧
    ∀ p : SourceAtlas surj dim m (g t) i hi,
      (∀ a, P (pullPicGerm D family Z family' q he t a) =
        orbitPull (V := V) hg t (p.pic a)) ∧
      (∀ a : HiggsGerm hf family (g t), H (pullHiggsGerm q hh he hg family' t a) =
        productPull (V := V) hg t (p.dol a))


/-- The coordinate laws determine the pair of analytic maps uniquely. -/
theorem represents_unique
    {P P' : PicGerm Z family' t ≃ V.OrbitGerm (testMap F g t) (center F t)}
    {H H' : HiggsGerm hh family' t ≃ V.ProductGerm (testMap F g t) (center F t)}
    (h : Represents surj dim q hh he hg family' surj' dim' m t P H)
    (h' : Represents surj dim q hh he hg family' surj' dim' m t P' H') :
    P = P' ∧ H = H' := by
  obtain ⟨i,hi⟩ := V.cover (g t)
  obtain ⟨⟨r⟩,f,_⟩ := h.2.2.2.2 i hi
  obtain ⟨_,f',_⟩ := h'.2.2.2.2 i hi
  have e : P = P' := by
    apply Equiv.ext
    intro a
    obtain ⟨x,rfl⟩ := (period_exact hh family' surj' dim' t).2.2 a
    exact ((f r).1 x).trans ((f' r).1 x).symm
  refine ⟨e,Equiv.ext ?_⟩
  intro u
  apply (V.productGermEquiv (testMap F g t) (center F t) i (testMem t i hi F)).injective
  rw [(f r).2.1,(f' r).2.1,e]

include hc in
theorem analyticComparison :
    ∃ (P : PicGerm Z family' t ≃ V.OrbitGerm (testMap F g t) (center F t))
      (H : HiggsGerm hh family' t ≃ V.ProductGerm (testMap F g t) (center F t)),
      Represents surj dim q hh he hg family' surj' dim' m t P H := by
  obtain ⟨j,hj⟩ := V.cover (g t)
  obtain ⟨b⟩ := testFrame_exists surj dim q hh he hg family' surj' dim' hc m t j hj
  refine ⟨b.picAtlas,b.dolAtlas,?_,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := b.picAtlas.surjective y
    obtain ⟨W,ht,a,e⟩ := picValue_full (hf := hh) (family := family') surj' dim' t x
    exact ⟨W,ht,a,congrArg b.picAtlas e⟩
  · intro U W x y hu hw
    rw [Equiv.apply_eq_iff_eq]
    exact picValue_eq (family := family') x y t hu hw
  · intro y
    obtain ⟨x,rfl⟩ := b.dolAtlas.surjective y
    obtain ⟨W,ht,a,e⟩ := higgsValue_full hh family' surj' dim' t x
    exact ⟨W,ht,a,congrArg b.dolAtlas e⟩
  · intro U W x y hu hw
    rw [Equiv.apply_eq_iff_eq]
    exact higgsValue_eq hh family' surj' dim' x y t hu hw
  · intro i hi
    obtain ⟨a⟩ := testFrame_exists surj dim q hh he hg family' surj' dim' hc m t i hi
    refine ⟨⟨a⟩,?_,sourceAtlas_exists surj dim m (g t) i hi,?_⟩
    · intro r
      rw [b.picAtlas_change hc r,b.dolAtlas_change hc r]
      refine ⟨r.picAtlas_exp,r.dolAtlas_components,?_,?_⟩
      · intro W a ht
        change r.picAtlas (Torus.toPicGerm hh family' surj' dim' t (a.val ⟨t,ht⟩)) = _
        rw [TestFrame.picAtlas,Equiv.trans_apply,Equiv.symm_apply_apply]
      · intro W a ht
        rw [higgsValue_dol,r.dolAtlas_components]
        simp only [TestFrame.picAtlas,Equiv.trans_apply,Equiv.symm_apply_apply]
    · intro p
      rw [b.picAtlas_change hc a,b.dolAtlas_change hc a]
      exact ⟨a.pic_pull p,a.dol_pull p⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
