import ComplexFiberBundle.Geometry.PeriodMaps.CurveCohomologyRank
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHodgeKernel

/-! Restriction of structure-sheaf classes to a holomorphic fiber. -/
noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace D X] [ChartedSpace (Coord 1) Y]

section Pullback
variable {U : Opens X} {e : Y → X}
    (he : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ e) (hm : ∀ y, e y ∈ U)

include he in
lemma pull_ox {y : Y} {u : X → ℂ} (hu : u ∈ oxCoeff D X (e y)) :
    u ∘ e ∈ oxCoeff (Coord 1) Y y := by
  change ∀ᶠ x in 𝓝 (e y), ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u x at hu
  change ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℂ,Coord 1) 𝓘(ℂ,ℂ) ⊤ (u ∘ e) z
  exact (he.continuous.continuousAt.eventually hu).mono fun z hz => hz.comp z (he z)

/-- Restrict both slots of an unrestricted-function representative. -/
def restrictCode (p : Code (oxCoeff D X) U) : Code (oxCoeff (Coord 1) Y) ⊤ where
  rep y z := p.rep (e y) (e z)
  lift y _ := by
    obtain ⟨u,hu⟩ := p.lift (e y) (hm y)
    refine ⟨u ∘ e,?_⟩
    filter_upwards [he.continuous.continuousAt.eventually hu] with z hz
    exact pull_ox he hz

theorem restrictCode_rep (p : Code (oxCoeff D X) U) (y z : Y) :
    (restrictCode he hm p).rep y z = p.rep (e y) (e z) := rfl

theorem restrictCode_modulo {p q : Code (oxCoeff D X) U} (h : Modulo p q) :
    Modulo (restrictCode he hm p) (restrictCode he hm q) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u ∘ e, fun y _ => pull_ox he (hu _ (hm y))⟩

/-- Holomorphic pullback of a class on an open set containing the image. -/
def restrictOne : HOne (oxCoeff D X) U → HolOne 1 Y :=
  Quot.lift (fun p => cls _ (restrictCode he hm p))
    (fun _ _ h => Quot.sound (restrictCode_modulo he hm h))

theorem restrictOne_clQ (p : Code (oxCoeff D X) U) :
    restrictOne he hm (clQ p) = cls _ (restrictCode he hm p) := rfl

theorem restrictOne_resH {V : Opens X} (i : V ≤ U) (hn : ∀ y, e y ∈ V)
    (p : HOne (oxCoeff D X) U) :
    restrictOne he hn (resH i p) = restrictOne he hm p := by
  exact Quot.inductionOn p (fun _ => rfl)

theorem restrictOne_add (p q r : Code (oxCoeff D X) U)
    (h : ∀ x y, r.rep (e x) (e y) = p.rep (e x) (e y) + q.rep (e x) (e y)) :
    restrictOne he hm (clQ r) = restrictOne he hm (clQ p) + restrictOne he hm (clQ q) := by
  rw [restrictOne_clQ,restrictOne_clQ,restrictOne_clQ,← cls_add]
  exact cls_ext _ h

end Pullback

/-- Linearity on the quotient can be checked on the two slots of a
representative. The sum may have any finite index set. -/
theorem cls_add_sum {I : Type*} [Fintype I]
    (q : I → Code (oxCoeff (Coord 1) Y) ⊤)
    (p r : Code (oxCoeff (Coord 1) Y) ⊤) (a : I → ℂ)
    (h : ∀ x y, r.rep x y = p.rep x y + ∑ i, a i * (q i).rep x y) :
    cls _ r = cls _ p + ∑ i, a i • cls _ (q i) := by
  let K := oxCoeff (Coord 1) Y
  have hc : cochain K r = cochain K p + ∑ i, a i • cochain K (q i) := by
    apply Subtype.ext
    change r.rep = p.rep + (↑(∑ i, a i • cochain K (q i)) : Y → Y → ℂ)
    rw [Submodule.coe_sum]
    funext x y
    simp only [Pi.add_apply,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply]
    exact h x y
  apply (linear K).injective
  simp only [map_add,map_sum,map_smul]
  change (exacts K).mkQ (cochain K r) = (exacts K).mkQ (cochain K p) +
    ∑ i, a i • (exacts K).mkQ (cochain K (q i))
  rw [hc,map_add,map_sum]
  simp only [map_smul]

theorem cls_sum {I : Type*} [Fintype I]
    (q : I → Code (oxCoeff (Coord 1) Y) ⊤)
    (r : Code (oxCoeff (Coord 1) Y) ⊤) (a : I → ℂ)
    (h : ∀ x y, r.rep x y = ∑ i, a i * (q i).rep x y) :
    cls _ r = ∑ i, a i • cls _ (q i) := by
  let K := oxCoeff (Coord 1) Y
  have hr := cls_add_sum q (unrestricted K ⊤ 0) r a (fun x y => by
    change r.rep x y = 0 + _
    rw [zero_add,h])
  rw [cls_zero,zero_add] at hr
  exact hr

theorem restrictOne_weighted {I : Type*} [Fintype I] {U : Opens X} {e : Y → X}
    (he : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ e) (hm : ∀ y, e y ∈ U)
    (q : I → Code (oxCoeff D X) U) (p r : Code (oxCoeff D X) U)
    (a : I → X → ℂ) (b : I → ℂ) (ha : ∀ i y, a i (e y) = b i)
    (h : ∀ x y, r.rep (e x) (e y) = p.rep (e x) (e y) +
      ∑ i, a i (e y) * (q i).rep (e x) (e y)) :
    restrictOne he hm (clQ r) = restrictOne he hm (clQ p) +
      ∑ i, b i • restrictOne he hm (clQ (q i)) := by
  apply cls_add_sum (fun i => restrictCode he hm (q i)) (restrictCode he hm p)
    (restrictCode he hm r) b
  intro x y
  simpa only [restrictCode_rep,ha] using h x y


variable {E S : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] {f : X → S} {s : S}

/-- Evaluation of a holomorphic germ at its base point. -/
def analyticValue (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    (s : S) : AnalyticStalk E s →+* ℂ :=
  Germ.valueRingHom.comp (analyticRing E s).subtype

lemma analyticValue_rep {m : AnalyticStalk E s} {a : S → ℂ} (ha : m.val = ↑a) :
    analyticValue E s m = a s := by
  change m.val.value = a s
  rw [ha]
  exact Germ.value_ofFun a s

section Fiber
variable (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    {e : Y → X} (he : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ e)
    (hs : ∀ y, f (e y) = s)
include hs in
omit [TopologicalSpace Y] [ChartedSpace (Coord 1) Y] in
theorem image_in_preOpen {U : Opens S} (hU : s ∈ U) :
    ∀ y, e y ∈ preOpen hf.continuous U := by
  intro y
  change f (e y) ∈ U
  rwa [hs]

/-- Shrinking a representative's base neighborhood does not change
its restriction to the fiber. -/
def restrictGerm : oxGerm E D hf s → HolOne 1 Y := by
  refine Quot.lift (fun p : NeighborhoodClass hf.continuous (oxCoeff D X) s =>
    restrictOne he (image_in_preOpen hf hs p.mem) p.cls) ?_
  intro p q h
  obtain ⟨i,hi⟩ := h
  rw [← hi]
  exact (restrictOne_resH he (image_in_preOpen hf hs p.mem)
    (pre_le hf.continuous i) (image_in_preOpen hf hs q.mem) p.cls).symm

theorem restrictGerm_open {U : Opens S} (hU : s ∈ U)
    (p : HOne (oxCoeff D X) (preOpen hf.continuous U)) :
    restrictGerm hf he hs (openGerm hf.continuous _ U p hU) =
      restrictOne he (image_in_preOpen hf hs hU) p := rfl

theorem restrictGerm_rep {x : oxGerm E D hf s} {u : X → X → ℂ} (hx : x.Has u) :
    ∃ p : Code (oxCoeff (Coord 1) Y) ⊤, restrictGerm hf he hs x = cls _ p ∧
      ∀ y z, p.rep y z = u (e y) (e z) := by
  obtain ⟨U,hU,p,rfl,rfl⟩ := hx
  exact ⟨restrictCode he (image_in_preOpen hf hs hU) p,rfl,fun _ _ => rfl⟩

theorem restrictGerm_add (x y : oxGerm E D hf s) :
    restrictGerm hf he hs (x+y) = restrictGerm hf he hs x + restrictGerm hf he hs y := by
  obtain ⟨u,hu⟩ := oxGerm.has x
  obtain ⟨v,hv⟩ := oxGerm.has y
  obtain ⟨p,hp,p'⟩ := restrictGerm_rep hf he hs hu
  obtain ⟨q,hq,q'⟩ := restrictGerm_rep hf he hs hv
  obtain ⟨r,hr,r'⟩ := restrictGerm_rep hf he hs (hu.add hv)
  rw [hr,hp,hq,← cls_add]
  apply cls_ext
  intro z w
  change r.rep z w = p.rep z w + q.rep z w
  rw [r',p',q']
  rfl

theorem restrictGerm_smul (m : AnalyticStalk E s) (x : oxGerm E D hf s) :
    restrictGerm hf he hs (m • x) = analyticValue E s m • restrictGerm hf he hs x := by
  obtain ⟨u,hu⟩ := oxGerm.has x
  obtain ⟨a,ha⟩ := oxGerm.scalar m
  obtain ⟨p,hp,p'⟩ := restrictGerm_rep hf he hs hu
  obtain ⟨r,hr,r'⟩ := restrictGerm_rep hf he hs (hu.smul ha)
  rw [hr,hp,← cls_smul,analyticValue_rep ha]
  apply cls_ext
  intro z w
  change r.rep z w = a s * p.rep z w
  rw [r',p',hs]

/-- Base germs act on the restricted class through evaluation at s. -/
def restrictGermLinear : oxGerm E D hf s →ₛₗ[analyticValue E s] HolOne 1 Y where
  toFun := restrictGerm hf he hs
  map_add' := restrictGerm_add hf he hs
  map_smul' := restrictGerm_smul hf he hs

end Fiber

section ActualFiber
variable (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) [ChartedSpace (Coord 1) (CurveFiber f s)]
    (hin : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun x : CurveFiber f s => x.val))

/-- Evaluation of the first higher direct image of the structure sheaf
in the first structure-sheaf cohomology of the actual level set. -/
def fiberRestriction :
    oxGerm E D hf s →ₛₗ[analyticValue E s] HolOne 1 (CurveFiber f s) :=
  restrictGermLinear hf hin (fun x => x.property)

theorem fiberRestriction_open {U : Opens S} (hU : s ∈ U)
    (p : HOne (oxCoeff D X) (preOpen hf.continuous U)) :
    fiberRestriction hf hin (openGerm hf.continuous _ U p hU) =
      restrictOne hin (image_in_preOpen hf (fun x : CurveFiber f s => x.property) hU) p := rfl

end ActualFiber

/-- In a finite-dimensional complex atlas ordinary complex differentiability
of the inclusion gives the regularity required to pull back holomorphic germs. -/
theorem inclusion_analytic [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X]
    [IsManifold 𝓘(ℂ,Coord 1) 1 Y] {e : Y → X}
    (he : MDifferentiable 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) e) :
    ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ e := by
  intro y
  let u := chartAt (Coord 1) y
  let b := chartAt D (e y)
  let g := b ∘ e ∘ u.symm
  let W := u.target ∩ u.symm ⁻¹' (e ⁻¹' b.source)
  have ow : IsOpen W := u.isOpen_inter_preimage_symm (b.open_source.preimage he.continuous)
  have hy : u y ∈ W := by
    refine ⟨u.map_source (mem_chart_source _ y), ?_⟩
    change e (u.symm (u y)) ∈ b.source
    rw [u.left_inv (mem_chart_source _ y)]
    exact mem_chart_source D (e y)
  have d : DifferentiableOn ℂ g W := by
    intro x hx
    have du := (mdifferentiable_chart (I := 𝓘(ℂ,Coord 1)) y).mdifferentiableAt_symm hx.1
    have db := (mdifferentiable_chart (I := 𝓘(ℂ,D)) (e y)).mdifferentiableAt hx.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((db.comp _ (he (u.symm x))).comp x du)).differentiableWithinAt
  let := NormedSpace.restrictScalars ℝ ℂ (Coord 1)
  let := NormedSpace.restrictScalars ℝ ℂ D
  have h : ContDiffAt ℂ ⊤ g (u y) :=
    (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd ow d _ hy).contDiffAt
  have hd := h.contDiffWithinAt (s := range 𝓘(ℂ,Coord 1))
  exact contMDiffAt_iff.mpr ⟨(he y).continuousAt, by simpa [g,u,b,mfld_simps] using hd⟩

section WeightedGerms
variable {I : Type*} [Fintype I] {V : Opens S}

/-- A coefficient defined on the chosen open neighborhood acts by its germ. -/
def analyticSectionValue {c : S → ℂ} (hc : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ c V)
    (hV : s ∈ V) : AnalyticStalk E s :=
  ⟨↑c,(analyticGerms_iff E s c).mpr
    ((V.isOpen.eventually_mem hV).mono fun _ ht =>
      hc.contMDiffAt (V.isOpen.mem_nhds ht))⟩

/-- Class of a cocycle in the stalk of the first higher direct image. -/
def codeGerm (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hV : s ∈ V)
    (p : Code (oxCoeff D X) (preOpen hf.continuous V)) : oxGerm E D hf s :=
  openGerm hf.continuous _ V (clQ p) hV

omit [Fintype I] in
private lemma sum_has {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f}
    (u : I → oxGerm E D hf s) (r : I → X → X → ℂ)
    (hu : ∀ i, (u i).Has (r i)) (t : Finset I) :
    oxGerm.Has (∑ i ∈ t, u i) (∑ i ∈ t, r i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (oxGerm.has_zero (hf := hf) (s := s))
  | @insert i t hi h =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (hu i).add h

theorem germ_add_sum' (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hV : s ∈ V)
    (q : I → Code (oxCoeff D X) (preOpen hf.continuous V))
    (p r : Code (oxCoeff D X) (preOpen hf.continuous V)) (c : I → S → ℂ)
    (a : I → AnalyticStalk E s) (ha : ∀ i, (a i).val = ↑(c i))
    (h : ∀ x y, r.rep x y = p.rep x y + ∑ i, c i (f y) * (q i).rep x y) :
    codeGerm hf hV r =
      codeGerm hf hV p +
      ∑ i, a i • codeGerm hf hV (q i) := by
  let g := codeGerm hf hV
  have hg (b) : oxGerm.Has (g b) b.rep := ⟨V,hV,b,rfl,rfl⟩
  have ht := sum_has (fun i => a i • g (q i))
    (fun i x y => c i (f y) * (q i).rep x y)
    (fun i => (hg (q i)).smul (ha i)) Finset.univ
  apply (hg r).eq ((hg p).add ht)
  funext x y
  simpa only [Pi.add_apply, Finset.sum_apply] using h x y

theorem germ_add_sum (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hV : s ∈ V)
    (q : I → Code (oxCoeff D X) (preOpen hf.continuous V))
    (p r : Code (oxCoeff D X) (preOpen hf.continuous V)) (c : I → S → ℂ)
    (hc : ∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (c i) V)
    (h : ∀ x y, r.rep x y = p.rep x y + ∑ i, c i (f y) * (q i).rep x y) :
    codeGerm hf hV r =
      codeGerm hf hV p +
      ∑ i, analyticSectionValue (hc i) hV •
        codeGerm hf hV (q i) :=
  germ_add_sum' hf hV q p r c (fun i => analyticSectionValue (hc i) hV) (fun _ => rfl) h

end WeightedGerms

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
