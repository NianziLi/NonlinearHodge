import NonlinearBKNMorphism.Examples.EllipticSections.FlatNonHiggs
import NonlinearBKNMorphism.Examples.Sections.Translations

/-!
# Elliptic translation suspensions

Example 4.20 for two arbitrary period pairs. The compact total space is
a quotient of ℂ². The real shear identifies the topology and the covering
charts define the complex structure. We prove the exact orbit relation,
differentiate the fibers and horizontal leaves, and prove that no proper
subgroup defined locally by analytic equations contains the monodromy.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections
open Subexamples.Conic.Elliptic Complex Filter Topology Set MeasureTheory
open scoped Manifold ContDiff
variable (L M : PeriodPair) (a : Base M)

/-- Real-linear correction used only to identify the underlying topological bundle. -/
def correction : ℂ →L[ℝ] ℂ :=
  ((L.basis.coord 0).smulRight ((covering M).surjective a).choose).toContinuousLinearMap

def shear : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun v := (v.1, v.2 + correction L M a v.1)
  invFun v := (v.1, v.2 - correction L M a v.1)
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def gauge : (ℂ × ℂ) →+ Base L × Base M where
  toFun v := (projection L v.1, projection M (v.2 + correction L M a v.1))
  map_zero' := by simp
  map_add' u v := by simp; abel

abbrev lattice := (gauge L M a).ker
abbrev Space := (ℂ × ℂ) ⧸ lattice L M a
abbrev quotient : (ℂ × ℂ) →+ Space L M a := QuotientAddGroup.mk' (lattice L M a)

scoped instance discrete : DiscreteTopology (lattice L M a) := by
  have mem (p : lattice L M a) : (shear L M a p.val).1 ∈ L.lattice ∧
      (shear L M a p.val).2 ∈ M.lattice := by
    have e : gauge L M a p.val = 0 := p.property
    exact ⟨(QuotientAddGroup.eq_zero_iff (N := group L) _).mp (congrArg Prod.fst e),
      (QuotientAddGroup.eq_zero_iff (N := group M) _).mp (congrArg Prod.snd e)⟩
  let j : lattice L M a → L.lattice × M.lattice :=
    fun p ↦ (⟨_,(mem p).1⟩,⟨_,(mem p).2⟩)
  have hc := (shear L M a).continuous.comp (continuous_subtype_val (p := fun p ↦ p ∈ lattice L M a))
  refine DiscreteTopology.of_continuous_injective (f := j)
    ((hc.fst.subtype_mk _).prodMk (hc.snd.subtype_mk _)) ?_
  intro u v h
  apply Subtype.ext
  apply (shear L M a).injective
  exact Prod.ext (congrArg (fun p : L.lattice × M.lattice ↦ p.1.val) h)
    (congrArg (fun p : L.lattice × M.lattice ↦ p.2.val) h)

scoped instance latticeClosed : IsClosed (lattice L M a : Set (ℂ × ℂ)) :=
  AddSubgroup.isClosed_of_discreteTopology

theorem spaceCover : IsAddQuotientCoveringMap (quotient L M a) (lattice L M a) :=
  (lattice L M a).isAddQuotientCoveringMap_of_comm
    (isDiscrete_iff_discreteTopology.mpr (discrete L M a))

theorem surj : Function.Surjective (gauge L M a) := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := (covering L).surjective x
  obtain ⟨v,rfl⟩ := (covering M).surjective y
  exact ⟨(shear L M a).symm (u,v),
    congrArg (Prod.map (projection L) (projection M)) ((shear L M a).apply_symm_apply (u,v))⟩

def trivialization : Space L M a ≃ₜ Base L × Base M := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (gauge L M a) (surj L M a)
  have ho : IsOpenMap (gauge L M a) :=
    ((QuotientAddGroup.isOpenMap_coe (N := group L)).prodMap
      (QuotientAddGroup.isOpenMap_coe (N := group M))).comp (shear L M a).isOpenMap
  have hc : Continuous (gauge L M a) :=
    ((covering L).continuous.prodMap (covering M).continuous).comp (shear L M a).continuous
  refine e.toEquiv.toHomeomorph fun s ↦ ?_
  rw [← (QuotientAddGroup.isQuotientMap_mk (lattice L M a)).isOpen_preimage]
  exact (ho.isQuotientMap hc (surj L M a)).isOpen_preimage

@[simp] theorem trivialization_quotient (p : ℂ × ℂ) :
    trivialization L M a (quotient L M a p) = gauge L M a p := rfl

scoped instance spaceCompact : CompactSpace (Space L M a) :=
  (trivialization L M a).symm.compactSpace

scoped instance spaceConnected : ConnectedSpace (Space L M a) :=
  (spaceCover L M a).surjective.connectedSpace (spaceCover L M a).continuous

def project (x : Space L M a) : Base L := (trivialization L M a x).1

theorem project_quotient (v : ℂ × ℂ) :
    project L M a (quotient L M a v) = projection L v.1 := rfl

theorem proper : IsProperMap (project L M a) :=
  (trivialization L M a).continuous.fst.isProperMap

def fiber (s : ℂ) (y : Base M) : Space L M a :=
  (trivialization L M a).symm (projection L s, y + projection M (correction L M a s))

theorem fiber_quotient (s z : ℂ) :
    fiber L M a s (projection M z) = quotient L M a (s,z) := by
  apply (trivialization L M a).injective
  rw [fiber,Homeomorph.apply_symm_apply,trivialization_quotient]
  simp [gauge]

theorem project_fiber (s : ℂ) (y : Base M) :
    project L M a (fiber L M a s y) = projection L s := by
  simp [project,fiber]

theorem fiber_bijective (s : ℂ) :
    Function.Bijective (fun y : Base M ↦ (⟨fiber L M a s y,project_fiber L M a s y⟩ :
      {x : Space L M a // project L M a x = projection L s})) := by
  constructor
  · intro u v h
    have hh : fiber L M a s u = fiber L M a s v := congrArg Subtype.val h
    simpa [fiber] using hh
  · rintro ⟨x,hx⟩
    refine ⟨(trivialization L M a x).2 - projection M (correction L M a s), ?_⟩
    apply Subtype.ext
    apply (trivialization L M a).injective
    change trivialization L M a (fiber L M a _ _) = trivialization L M a x
    rw [fiber,Homeomorph.apply_symm_apply,sub_add_cancel]
    exact Prod.ext hx.symm rfl

def shift (n : ℤ × ℤ) := n.1 • L.ω₁ + n.2 • L.ω₂

theorem shift_zero (n : ℤ × ℤ) : projection L (shift L n) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact PeriodPair.mem_lattice.mpr ⟨n.1,n.2, by simp [shift,zsmul_eq_mul]⟩

theorem correction_shift (n : ℤ × ℤ) :
    projection M (correction L M a (shift L n)) = Translations.period a n := by
  have h₁ : correction L M a L.ω₁ = ((covering M).surjective a).choose := by
    change L.basis.coord 0 L.ω₁ • ((covering M).surjective a).choose = _
    rw [← L.basis_zero,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp
  have h₂ : correction L M a L.ω₂ = 0 := by
    change L.basis.coord 0 L.ω₂ • ((covering M).surjective a).choose = _
    rw [← L.basis_one,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp
  rw [shift,map_add,map_zsmul,map_zsmul,h₁,h₂,smul_zero,add_zero,map_zsmul,
    ((covering M).surjective a).choose_spec]
  rfl

/-- The endpoint of the horizontal lift around a period acts by the prescribed translation. -/
theorem monodromy (s : ℂ) (y : Base M) (n : ℤ × ℤ) :
    fiber L M a (s + shift L n) y = fiber L M a s (y + Translations.period a n) := by
  rw [fiber,fiber,map_add,shift_zero,add_zero,map_add,map_add,correction_shift]
  congr 2
  abel

def spaceChart (z : (ℂ × ℂ)) : OpenPartialHomeomorph (Space L M a) (ℂ × ℂ) :=
  ((spaceCover L M a).isLocalHomeomorph (quotient L M a) (lattice L M a)).localInverseAt z

theorem spaceChart_symm (z : (ℂ × ℂ)) : ⇑(spaceChart L M a z).symm = quotient L M a :=
  IsLocalHomeomorph.localInverseAt_symm _ _

theorem spaceChart_right (z : (ℂ × ℂ)) {s : Space L M a} (hs : s ∈ (spaceChart L M a z).source) :
    quotient L M a (spaceChart L M a z s) = s := by
  rw [← spaceChart_symm L M a z]
  exact (spaceChart L M a z).left_inv hs

scoped instance spaceCharts : ChartedSpace (ℂ × ℂ) (Space L M a) where
  atlas := range (spaceChart L M a)
  chartAt s := spaceChart L M a ((spaceCover L M a).surjective s).choose
  mem_chart_source s := by
    generalize h : ((spaceCover L M a).surjective s).choose = z
    have hz : quotient L M a z = s := h ▸ ((spaceCover L M a).surjective s).choose_spec
    rw [← hz]
    exact ((spaceCover L M a).isLocalHomeomorph (quotient L M a) (lattice L M a)).apply_self_mem_localInverseAt_source
  chart_mem_atlas _ := mem_range_self _

theorem translated (z p : (ℂ × ℂ)) (h : quotient L M a p ∈ (spaceChart L M a z).source) :
    ∃ c : (ℂ × ℂ), (fun y ↦ spaceChart L M a z (quotient L M a y)) =ᶠ[𝓝 p] fun y ↦ y + c := by
  let c := spaceChart L M a z (quotient L M a p) - p
  have hc : quotient L M a c = 0 := by unfold c; rw [map_sub,spaceChart_right _ _ _ _ h,sub_self]
  have ha : p + c ∈ (spaceChart L M a z).target := by
    rw [show p + c = spaceChart L M a z (quotient L M a p) from add_sub_cancel _ _]
    exact (spaceChart L M a z).map_source h
  refine ⟨c, ?_⟩
  have ht := (continuousAt_id.add (continuousAt_const (y := c) ) : ContinuousAt
    (fun y : (ℂ × ℂ) ↦ y + c) p).preimage_mem_nhds ((spaceChart L M a z).open_target.mem_nhds ha)
  filter_upwards [ht] with y hy
  have e := (spaceChart L M a z).right_inv (show y + c ∈ (spaceChart L M a z).target from hy)
  rwa [spaceChart_symm,map_add,hc,add_zero] at e

local notation "K" => 𝓘(ℂ, ℂ × ℂ)

scoped instance spaceManifold : IsManifold K ∞ (Space L M a) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨b,rfl⟩ z hz
  have h : (spaceChart L M a p).symm z ∈ (spaceChart L M a b).source := hz.1.2
  rw [spaceChart_symm] at h
  obtain ⟨c,hc⟩ := translated L M a b z h
  have hd : ContDiffAt ℂ ∞ (fun w ↦ spaceChart L M a b (quotient L M a w)) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc
  change ContDiffWithinAt ℂ ∞ (fun w ↦ spaceChart L M a b ((spaceChart L M a p).symm w)) _ z
  rw [spaceChart_symm]
  exact hd.contDiffWithinAt


local notation "J" => 𝓘(ℂ, ℂ)

theorem project_derivative (x : Space L M a) :
    HasMFDerivAt K J (project L M a) x (ContinuousLinearMap.fst ℂ ℂ ℂ) := by
  let u := ((spaceCover L M a).surjective x).choose
  let v := ((covering L).surjective (project L M a x)).choose
  let p := spaceChart L M a u x
  have h : projection L p.1 ∈ (atlasChart L v).source := by
    rw [← project_quotient L M a p, show quotient L M a p = x from
      spaceChart_right L M a u (mem_chart_source _ x)]
    exact mem_chart_source ℂ _
  obtain ⟨c,hc⟩ := translation L v _ h
  have he : (fun z ↦ atlasChart L v (project L M a ((spaceChart L M a u).symm z))) =ᶠ[𝓝 p]
      fun z : ℂ × ℂ ↦ z.1 + c := by
    rw [spaceChart_symm]
    exact hc.comp_tendsto continuous_fst.continuousAt
  exact ⟨(trivialization L M a).continuous.fst.continuousAt,
    ((((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).add_const c).congr_of_eventuallyEq
      he).hasFDerivWithinAt⟩

theorem fiber_derivative (s : ℂ) (y : Base M) :
    HasMFDerivAt J K (fiber L M a s) y (ContinuousLinearMap.inr ℂ ℂ ℂ) := by
  let u := ((covering M).surjective y).choose
  let v := ((spaceCover L M a).surjective (fiber L M a s y)).choose
  let z := atlasChart M u y
  have h : quotient L M a (s,z) ∈ (spaceChart L M a v).source := by
    rw [← fiber_quotient, show projection M z = y from atlasChart_right M u (mem_chart_source _ y)]
    exact mem_chart_source (ℂ × ℂ) _
  obtain ⟨c,hc⟩ := translated L M a v _ h
  have he : (fun w ↦ spaceChart L M a v (fiber L M a s ((atlasChart M u).symm w))) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (s,w) + c := by
    simp only [atlasChart_symm,fiber_quotient]
    exact hc.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hd : HasFDerivAt (fun w : ℂ ↦ (s,w)) (ContinuousLinearMap.inr ℂ ℂ ℂ) z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  have hf : Continuous (fiber L M a s) :=
    (trivialization L M a).symm.continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  exact ⟨hf.continuousAt,((hd.add_const c).congr_of_eventuallyEq he).hasFDerivWithinAt⟩

def leaf (y : Base M) (s : ℂ) := fiber L M a s y

theorem leaf_derivative (y : Base M) (s : ℂ) :
    HasMFDerivAt J K (leaf L M a y) s (ContinuousLinearMap.inl ℂ ℂ ℂ) := by
  obtain ⟨z,rfl⟩ := (covering M).surjective y
  have ef : leaf L M a (projection M z) = fun w ↦ quotient L M a (w,z) :=
    funext fun w ↦ fiber_quotient L M a w z
  rw [ef]
  let v := ((spaceCover L M a).surjective (quotient L M a (s,z))).choose
  have h : quotient L M a (s,z) ∈ (spaceChart L M a v).source := mem_chart_source _ _
  obtain ⟨c,hc⟩ := translated L M a v _ h
  have he : (fun w ↦ spaceChart L M a v (quotient L M a (w,z))) =ᶠ[𝓝 s]
      fun w : ℂ ↦ (w,z) + c :=
    hc.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hd : HasFDerivAt (fun w : ℂ ↦ (w,z)) (ContinuousLinearMap.inl ℂ ℂ ℂ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const z s)
  exact ⟨((spaceCover L M a).continuous.comp
    (continuous_id.prodMk continuous_const)).continuousAt,
    ((hd.add_const c).congr_of_eventuallyEq he).hasFDerivWithinAt⟩

/-- Invariant chart representatives of the relative form. -/
theorem area_transition (u v z : ℂ × ℂ)
    (hz : z ∈ ((spaceChart L M a u).symm.trans (spaceChart L M a v)).source) :
    Square.totalForm.compContinuousLinearMap (fderiv ℝ
      ((spaceChart L M a u).symm.trans (spaceChart L M a v)) z) = Square.totalForm := by
  have h := hz.2
  change (spaceChart L M a u).symm z ∈ (spaceChart L M a v).source at h
  rw [spaceChart_symm] at h
  obtain ⟨c,hc⟩ := translated L M a v z h
  change Square.totalForm.compContinuousLinearMap
    (fderiv ℝ (fun p ↦ spaceChart L M a v ((spaceChart L M a u).symm p)) z) = _
  have hd : HasFDerivAt (fun y ↦ y + c) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) z :=
    (hasFDerivAt_id z).add_const c
  rw [spaceChart_symm,hc.fderiv_eq,hd.fderiv]
  rfl

theorem area_type (v w : ℂ × ℂ) :
    Square.totalForm ![I • v,I • w] = Square.totalForm ![v,w] := by
  rw [Square.total_eval,Square.total_eval]
  simp [Square.area]
  ring

theorem vertical_area (s : ℂ) (y : Base M) (v w : ℂ) :
    let A : ℂ →L[ℂ] ℂ × ℂ := mfderiv J K (fiber L M a s) y
    Square.totalForm ![A v,A w] = Square.areaForm ![v,w] := by
  dsimp only
  rw [(fiber_derivative L M a s y).mfderiv,Square.total_eval,Square.areaForm_apply]
  rfl

theorem horizontal (s : ℂ) (y : Base M) (v : ℂ) (X : ℂ × ℂ) :
    let D : (ℂ × ℂ) →L[ℂ] ℂ := mfderiv K J (project L M a) (fiber L M a s y)
    let T : ℂ →L[ℂ] ℂ × ℂ := mfderiv J K (leaf L M a y) s
    D X = v ∧ (∀ w : ℂ, Square.totalForm ![X,(0,w)] = 0) ↔ X = T v := by
  dsimp only
  rw [Square.horizontal_iff,(project_derivative L M a _).mfderiv,
    (leaf_derivative L M a _ _).mfderiv]
  change X.1 = v ∧ X.2 = 0 ↔ X = (v,0)
  rw [Prod.ext_iff]

theorem horizontal_area (s : ℂ) (y : Base M) (v w : ℂ) :
    let T : ℂ →L[ℂ] ℂ × ℂ := mfderiv J K (leaf L M a y) s
    Square.totalForm ![T v,T w] = 0 := by
  dsimp only
  rw [(leaf_derivative L M a _ _).mfderiv,Square.total_eval]
  change Square.area 0 0 = 0
  simp [Square.area]

theorem translate_derivative (b y : Base M) :
    HasMFDerivAt J J (fun t : Base M ↦ t + b) y (ContinuousLinearMap.id ℂ ℂ) := by
  obtain ⟨w,rfl⟩ := (covering M).surjective b
  let u := ((covering M).surjective y).choose
  let v := ((covering M).surjective (y + projection M w)).choose
  let z := atlasChart M u y
  have h : projection M (z + w) ∈ (atlasChart M v).source := by
    rw [map_add, show projection M z = y from atlasChart_right M u (mem_chart_source _ y)]
    exact mem_chart_source ℂ _
  obtain ⟨c,hc⟩ := translation M v _ h
  have he : (fun t ↦ atlasChart M v ((atlasChart M u).symm t + projection M w)) =ᶠ[𝓝 z]
      fun t : ℂ ↦ t + w + c := by
    simp only [atlasChart_symm,← map_add]
    exact hc.comp_tendsto (continuous_id.add continuous_const).continuousAt
  exact ⟨(continuous_id.add continuous_const).continuousAt,
    ((((hasFDerivAt_id z).add_const w).add_const c).congr_of_eventuallyEq he).hasFDerivWithinAt⟩

theorem holomorphic_isometries (b : Base M) :
    MDifferentiable J J (fun t : Base M ↦ t + b) ∧
    ∀ (y : Base M) (v w : ℂ),
      let A : ℂ →L[ℂ] ℂ := mfderiv J J (fun t : Base M ↦ t + b) y
      ‖A v‖ = ‖v‖ ∧ Square.areaForm ![A v,A w] = Square.areaForm ![v,w] := by
  refine ⟨fun y ↦ (translate_derivative M b y).mdifferentiableAt,?_⟩
  intro y v w
  dsimp only
  rw [(translate_derivative M b y).mfderiv]
  exact ⟨rfl,rfl⟩

theorem flat_connection (p : ℂ × ℂ) (v w : ℂ) :
    Linearization.RealChart.curvature (fun _ ↦ (0 : ℂ →L[ℝ] ℂ)) (fun _ ↦ v) (fun _ ↦ w) p = 0 ∧
    VectorField.lieBracket ℂ (fun _ : ℂ ↦ (0:ℂ)) (fun _ ↦ 0) = 0 := by
  refine ⟨Square.curvature _ _ _ _,?_⟩
  funext z
  simp [VectorField.lieBracket]

/-- Equations in the covering coordinate at the identity. No finiteness
of the subgroup or discreteness of the period image is assumed. -/
def AnalyticSubgroup (Z : AddSubgroup (Base M)) : Prop :=
  ∃ (n : ℕ) (f : Fin n → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), projection M z ∈ Z ↔ ∀ i, f i z = 0

theorem finite_of_proper (Z : AddSubgroup (Base M)) (hz : AnalyticSubgroup M Z)
    (hne : Z ≠ ⊤) : (Z : Set (Base M)).Finite := by
  obtain ⟨n,f,hf,he⟩ := hz
  have hop : IsOpenMap (projection M) := QuotientAddGroup.isOpenMap_coe
  have eq : Filter.map (projection M) (𝓝 0) = 𝓝 0 := by
    rw [hop.map_nhds_eq (covering M).continuous.continuousAt,map_zero]
  by_cases h : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), f i z = 0
  · have hn : (Z : Set (Base M)) ∈ 𝓝 (0 : Base M) := by
      rw [← eq]
      change ∀ᶠ z in 𝓝 (0 : ℂ), projection M z ∈ Z
      filter_upwards [he, Filter.eventually_all.mpr h] with z hz hall using hz.mpr hall
    have ho := Z.isOpen_of_mem_nhds hn
    have ht := IsClopen.eq_univ ⟨Z.isClosed_of_isOpen ho,ho⟩ ⟨0,Z.zero_mem⟩
    exact (hne (SetLike.ext' ht)).elim
  rw [not_forall] at h
  obtain ⟨i,hi⟩ := h
  have hi' := (hf i).eventually_eq_zero_or_eventually_ne_zero.resolve_left hi
  have hs : ∀ᶠ y in 𝓝 (0 : Base M), y ∈ Z → y = 0 := by
    rw [← eq,Filter.eventually_map]
    filter_upwards [he,eventually_nhdsWithin_iff.mp hi'] with z hz hn hz'
    have h0 : z = 0 := Classical.byContradiction fun hnz ↦ hn hnz (hz.mp hz' i)
    rw [h0,map_zero]
  have hd : DiscreteTopology Z := by
    apply discreteTopology_iff_isOpen_singleton_zero.mpr
    apply isOpen_iff_mem_nhds.mpr
    rintro y (rfl : y = 0)
    have hc : Tendsto (fun x : Z ↦ x.val) (𝓝 0) (𝓝 (0 : Base M)) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hc.eventually hs] with x hx using Subtype.ext (hx x.property)
  exact AddSubgroup.isClosed_of_discreteTopology.isCompact.finite
    (isDiscrete_iff_discreteTopology.mpr hd)

theorem dense_period (ha : ¬ IsOfFinAddOrder a) {Z : AddSubgroup (Base M)}
    (hz : AnalyticSubgroup M Z) (hs : range (Translations.period a) ⊆ Z) :
    Z = ⊤ :=
  Translations.elliptic_closure ha Z hs (finite_of_proper M Z hz)

/-- Equality in the total space is precisely the suspension relation. -/
theorem orbit_iff (s t : ℂ) (y z : Base M) :
    fiber L M a s y = fiber L M a t z ↔
      ∃ n : ℤ × ℤ, s = t + shift L n ∧ z = y + Translations.period a n := by
  constructor
  · intro h
    have he : projection L s = projection L t := by
      rw [← project_fiber L M a s y,h,project_fiber]
    have hd : projection L (s - t) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨m,n,hp⟩ := PeriodPair.mem_lattice.mp
      (show s - t ∈ L.lattice from (QuotientAddGroup.eq_zero_iff (N := group L) _).mp hd)
    have hs : s = t + shift L (m,n) := by
      have e : shift L (m,n) = s - t := by simpa [shift,zsmul_eq_mul] using hp
      rw [e,add_sub_cancel]
    refine ⟨(m,n),hs,?_⟩
    rw [hs,monodromy] at h
    apply (fiber_bijective L M a t).1
    exact Subtype.ext h.symm
  · rintro ⟨n,rfl,rfl⟩
    exact monodromy L M a _ _ _

theorem global_example420 (ha : ¬ IsOfFinAddOrder a) :
    CompactSpace (Space L M a) ∧ IsProperMap (project L M a) ∧
    MDifferentiable K J (project L M a) ∧
    (∀ (s : ℂ) (y : Base M) (n : ℤ × ℤ), MDifferentiable J K (leaf L M a y) ∧
      project L M a (leaf L M a y s) = projection L s ∧
      leaf L M a y (s + shift L n) = fiber L M a s (y + Translations.period a n)) ∧
    (range (Translations.period a)).Infinite ∧
    (∀ Z : AddSubgroup (Base M), AnalyticSubgroup M Z →
      range (Translations.period a) ⊆ Z → Z = ⊤) ∧
    ∀ n (A : Base M → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, MDifferentiable J J (fun z ↦ A z i j)) → ¬ Function.Injective A := by
  obtain ⟨hi,hn⟩ := Translations.elliptic_translation ha
  exact ⟨spaceCompact L M a,proper L M a,
    fun x ↦ (project_derivative L M a x).mdifferentiableAt,
    fun s y n ↦ ⟨fun z ↦ (leaf_derivative L M a y z).mdifferentiableAt,
      project_fiber L M a s y, monodromy L M a s y n⟩,
    hi,fun _ ↦ dense_period M a ha,hn⟩

end NonlinearBKNMorphism.Examples.EllipticSections
