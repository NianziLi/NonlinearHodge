import NonlinearBKNMorphism.Examples.EllipticSections.Suspension

/-!
# Affine line suspension over an arbitrary elliptic curve

Example 4.21. The total space is the quotient by a graph of periods.
The covering charts are defined on entire fibers, with holomorphic
transition maps acting by translations. The noncompact fiber uses
the zero real Lie algebra and its zero comoment.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.Affine
open Subexamples.Conic.Elliptic Complex Filter Topology Set
open scoped Manifold ContDiff
variable (L : PeriodPair) (b : ℂ)

/-- Real-linear correction used only to identify the underlying topological bundle. -/
def correction : ℂ →L[ℝ] ℂ :=
  ((L.basis.coord 0).smulRight b).toContinuousLinearMap

def shear : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun v := (v.1, v.2 + correction L b v.1)
  invFun v := (v.1, v.2 - correction L b v.1)
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def gauge : (ℂ × ℂ) →+ Base L × ℂ where
  toFun v := (projection L v.1, v.2 + correction L b v.1)
  map_zero' := by simp
  map_add' u v := by simp; abel

abbrev lattice := (gauge L b).ker
abbrev Space := (ℂ × ℂ) ⧸ lattice L b
abbrev quotient : (ℂ × ℂ) →+ Space L b := QuotientAddGroup.mk' (lattice L b)

theorem surj : Function.Surjective (gauge L b) := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := (covering L).surjective x
  exact ⟨(shear L b).symm (u,y),
    congrArg (Prod.map (projection L) id) ((shear L b).apply_symm_apply (u,y))⟩

def trivialization : Space L b ≃ₜ Base L × ℂ := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (gauge L b) (surj L b)
  have ho : IsOpenMap (gauge L b) :=
    ((QuotientAddGroup.isOpenMap_coe (N := group L)).prodMap
      (Homeomorph.refl ℂ).isOpenMap).comp (shear L b).isOpenMap
  have hc : Continuous (gauge L b) :=
    ((covering L).continuous.prodMap continuous_id).comp (shear L b).continuous
  refine e.toEquiv.toHomeomorph fun s ↦ ?_
  rw [← (QuotientAddGroup.isQuotientMap_mk (lattice L b)).isOpen_preimage]
  exact (ho.isQuotientMap hc (surj L b)).isOpen_preimage

@[simp] theorem trivialization_quotient (p : ℂ × ℂ) :
    trivialization L b (quotient L b p) = gauge L b p := rfl

scoped instance separated : T2Space (Space L b) :=
  (trivialization L b).symm.t2Space

scoped instance spaceConnected : ConnectedSpace (Space L b) :=
  (trivialization L b).symm.surjective.connectedSpace (trivialization L b).symm.continuous

def project (x : Space L b) : Base L := (trivialization L b x).1

theorem project_quotient (v : ℂ × ℂ) :
    project L b (quotient L b v) = projection L v.1 := rfl

def fiber (s y : ℂ) : Space L b := quotient L b (s,y)

theorem trivialization_fiber (s y : ℂ) :
    trivialization L b (fiber L b s y) = (projection L s,y + correction L b s) := rfl

theorem project_fiber (s y : ℂ) :
    project L b (fiber L b s y) = projection L s := by
  rfl

theorem fiber_bijective (s : ℂ) :
    Function.Bijective (fun y : ℂ ↦ (⟨fiber L b s y,project_fiber L b s y⟩ :
      {x : Space L b // project L b x = projection L s})) := by
  constructor
  · intro u v h
    have hh : fiber L b s u = fiber L b s v := congrArg Subtype.val h
    have he := congrArg (trivialization L b) hh
    simpa only [trivialization_fiber,Prod.mk.injEq,true_and,add_left_inj] using he
  · rintro ⟨x,hx⟩
    refine ⟨(trivialization L b x).2 - correction L b s, ?_⟩
    apply Subtype.ext
    apply (trivialization L b).injective
    change trivialization L b (fiber L b _ _) = trivialization L b x
    rw [trivialization_fiber,sub_add_cancel]
    exact Prod.ext hx.symm rfl

theorem correction_shift (n : ℤ × ℤ) :
    correction L b (shift L n) = Translations.period b n := by
  have h₁ : correction L b L.ω₁ = b := by
    change L.basis.coord 0 L.ω₁ • b = _
    rw [← L.basis_zero,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp
  have h₂ : correction L b L.ω₂ = 0 := by
    change L.basis.coord 0 L.ω₂ • b = _
    rw [← L.basis_one,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp
  rw [shift,map_add,map_zsmul,map_zsmul,h₁,h₂,smul_zero,add_zero]
  rfl

/-- The endpoint of the horizontal lift around a period acts by the prescribed translation. -/
theorem monodromy (s y : ℂ) (n : ℤ × ℤ) :
    fiber L b (s + shift L n) y = fiber L b s (y + Translations.period b n) := by
  apply (trivialization L b).injective
  rw [trivialization_fiber,trivialization_fiber,map_add,shift_zero,add_zero,map_add,correction_shift]
  congr 1
  abel

/-- Equality in the total space is precisely the suspension relation. -/
theorem orbit_iff (s t : ℂ) (y z : ℂ) :
    fiber L b s y = fiber L b t z ↔
      ∃ n : ℤ × ℤ, s = t + shift L n ∧ z = y + Translations.period b n := by
  constructor
  · intro h
    have he : projection L s = projection L t := by
      rw [← project_fiber L b s y,h,project_fiber]
    have hd : projection L (s - t) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨m,n,hp⟩ := PeriodPair.mem_lattice.mp
      (show s - t ∈ L.lattice from (QuotientAddGroup.eq_zero_iff (N := group L) _).mp hd)
    have hs : s = t + shift L (m,n) := by
      have e : shift L (m,n) = s - t := by simpa [shift,zsmul_eq_mul] using hp
      rw [e,add_sub_cancel]
    refine ⟨(m,n),hs,?_⟩
    rw [hs,monodromy] at h
    apply (fiber_bijective L b t).1
    exact Subtype.ext h.symm
  · rintro ⟨n,rfl,rfl⟩
    exact monodromy L b _ _ _


theorem continuous_quotient : Continuous (quotient L b) := continuous_quotient_mk'

theorem continuous_project : Continuous (project L b) :=
  (trivialization L b).continuous.fst

/-- In the chart above a base patch we retain the actual affine coordinate
of the lift. This coordinate is defined on the entire noncompact fiber. -/
def chartMap (s : ℂ) (x : Space L b) : ℂ × ℂ :=
  let t := atlasChart L s (project L b x)
  (t,(trivialization L b x).2 - correction L b t)

def spaceChart (s : ℂ) : OpenPartialHomeomorph (Space L b) (ℂ × ℂ) where
  toFun := chartMap L b s
  invFun := quotient L b
  source := project L b ⁻¹' (atlasChart L s).source
  target := Prod.fst ⁻¹' (atlasChart L s).target
  map_source' _ h := (atlasChart L s).map_source h
  map_target' p h := by
    change projection L p.1 ∈ (atlasChart L s).source
    rw [← atlasChart_symm L s]
    exact (atlasChart L s).map_target h
  left_inv' x h := by
    apply (trivialization L b).injective
    change trivialization L b (fiber L b _ _) = _
    rw [trivialization_fiber,atlasChart_right L s h,sub_add_cancel]
    rfl
  right_inv' p h := by
    have he := (atlasChart L s).right_inv (show p.1 ∈ (atlasChart L s).target from h)
    rw [atlasChart_symm] at he
    unfold chartMap
    rw [project_quotient,trivialization_quotient,he]
    simp [gauge]
  open_source := (atlasChart L s).open_source.preimage (continuous_project L b)
  open_target := (atlasChart L s).open_target.preimage continuous_fst
  continuousOn_toFun := by
    have h := (atlasChart L s).continuousOn.comp (continuous_project L b).continuousOn
      (mapsTo_preimage _ _)
    exact h.prodMk ((trivialization L b).continuous.snd.continuousOn.sub
      ((correction L b).continuous.comp_continuousOn h))
  continuousOn_invFun := (continuous_quotient L b).continuousOn

theorem spaceChart_symm (s : ℂ) : ⇑(spaceChart L b s).symm = quotient L b := rfl

theorem spaceChart_right (z : ℂ) {x : Space L b} (hs : x ∈ (spaceChart L b z).source) :
    quotient L b (spaceChart L b z x) = x := (spaceChart L b z).left_inv hs

scoped instance spaceCharts : ChartedSpace (ℂ × ℂ) (Space L b) where
  atlas := range (spaceChart L b)
  chartAt x := spaceChart L b ((covering L).surjective (project L b x)).choose
  mem_chart_source x := mem_chart_source ℂ (project L b x)
  chart_mem_atlas _ := mem_range_self _

theorem translated (z : ℂ) (p : ℂ × ℂ) (h : quotient L b p ∈ (spaceChart L b z).source) :
    ∃ c : (ℂ × ℂ), (fun y ↦ spaceChart L b z (quotient L b y)) =ᶠ[𝓝 p] fun y ↦ y + c := by
  let c := spaceChart L b z (quotient L b p) - p
  have hc : quotient L b c = 0 := by unfold c; rw [map_sub,spaceChart_right _ _ _ h,sub_self]
  have ha : p + c ∈ (spaceChart L b z).target := by
    rw [show p + c = spaceChart L b z (quotient L b p) from add_sub_cancel _ _]
    exact (spaceChart L b z).map_source h
  refine ⟨c, ?_⟩
  have ht := (continuousAt_id.add (continuousAt_const (y := c) ) : ContinuousAt
    (fun y : (ℂ × ℂ) ↦ y + c) p).preimage_mem_nhds ((spaceChart L b z).open_target.mem_nhds ha)
  filter_upwards [ht] with y hy
  have e := (spaceChart L b z).right_inv (show y + c ∈ (spaceChart L b z).target from hy)
  rwa [spaceChart_symm,map_add,hc,add_zero] at e

local notation "K" => 𝓘(ℂ, ℂ × ℂ)

scoped instance spaceManifold : IsManifold K ∞ (Space L b) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
  have h : (spaceChart L b p).symm z ∈ (spaceChart L b q).source := hz.1.2
  rw [spaceChart_symm] at h
  obtain ⟨c,hc⟩ := translated L b q z h
  have hd : ContDiffAt ℂ ∞ (fun w ↦ spaceChart L b q (quotient L b w)) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc
  change ContDiffWithinAt ℂ ∞ (fun w ↦ spaceChart L b q ((spaceChart L b p).symm w)) _ z
  rw [spaceChart_symm]
  exact hd.contDiffWithinAt


local notation "J" => 𝓘(ℂ, ℂ)

theorem project_derivative (x : Space L b) :
    HasMFDerivAt K J (project L b) x (ContinuousLinearMap.fst ℂ ℂ ℂ) := by
  let u := ((covering L).surjective (project L b x)).choose
  let p := spaceChart L b u x
  have h : projection L p.1 ∈ (atlasChart L u).source := by
    rw [← project_quotient L b p, show quotient L b p = x from
      spaceChart_right L b u (mem_chart_source _ x)]
    exact mem_chart_source ℂ _
  obtain ⟨c,hc⟩ := translation L u _ h
  have he : (fun z ↦ atlasChart L u (project L b ((spaceChart L b u).symm z))) =ᶠ[𝓝 p]
      fun z : ℂ × ℂ ↦ z.1 + c := by
    rw [spaceChart_symm]
    exact hc.comp_tendsto continuous_fst.continuousAt
  exact ⟨(trivialization L b).continuous.fst.continuousAt,
    ((((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).add_const c).congr_of_eventuallyEq
      he).hasFDerivWithinAt⟩


theorem quotient_derivative (p : ℂ × ℂ) :
    HasMFDerivAt K K (quotient L b) p (ContinuousLinearMap.id ℂ (ℂ × ℂ)) := by
  let u := ((covering L).surjective (project L b (quotient L b p))).choose
  have hp : quotient L b p ∈ (spaceChart L b u).source := mem_chart_source _ _
  obtain ⟨c,hc⟩ := translated L b u p hp
  exact ⟨(continuous_quotient L b).continuousAt,
    (((hasFDerivAt_id p).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩

theorem fiber_derivative (s y : ℂ) :
    HasMFDerivAt J K (fiber L b s) y (ContinuousLinearMap.inr ℂ ℂ ℂ) := by
  have hd : HasFDerivAt (fun z : ℂ ↦ (s,z)) (ContinuousLinearMap.inr ℂ ℂ ℂ) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  exact (quotient_derivative L b (s,y)).comp y hd.hasMFDerivAt

def leaf (y s : ℂ) := fiber L b s y

theorem leaf_derivative (y s : ℂ) :
    HasMFDerivAt J K (leaf L b y) s (ContinuousLinearMap.inl ℂ ℂ ℂ) := by
  have hd : HasFDerivAt (fun z : ℂ ↦ (z,y)) (ContinuousLinearMap.inl ℂ ℂ ℂ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)
  exact (quotient_derivative L b (s,y)).comp s hd.hasMFDerivAt

/-- Invariant chart representatives of the relative form. -/
theorem area_transition (u v : ℂ) (z : ℂ × ℂ)
    (hz : z ∈ ((spaceChart L b u).symm.trans (spaceChart L b v)).source) :
    Square.totalForm.compContinuousLinearMap (fderiv ℝ
      ((spaceChart L b u).symm.trans (spaceChart L b v)) z) = Square.totalForm := by
  have h := hz.2
  change (spaceChart L b u).symm z ∈ (spaceChart L b v).source at h
  rw [spaceChart_symm] at h
  obtain ⟨c,hc⟩ := translated L b v z h
  change Square.totalForm.compContinuousLinearMap
    (fderiv ℝ (fun p ↦ spaceChart L b v ((spaceChart L b u).symm p)) z) = _
  have hd : HasFDerivAt (fun y ↦ y + c) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) z :=
    (hasFDerivAt_id z).add_const c
  rw [spaceChart_symm,hc.fderiv_eq,hd.fderiv]
  rfl

theorem vertical_area (s y : ℂ) (v w : ℂ) :
    let A : ℂ →L[ℂ] ℂ × ℂ := mfderiv J K (fiber L b s) y
    Square.totalForm ![A v,A w] = Square.areaForm ![v,w] := by
  dsimp only
  rw [(fiber_derivative L b s y).mfderiv,Square.total_eval,Square.areaForm_apply]
  rfl

theorem horizontal (s y : ℂ) (v : ℂ) (X : ℂ × ℂ) :
    let D : (ℂ × ℂ) →L[ℂ] ℂ := mfderiv K J (project L b) (fiber L b s y)
    let T : ℂ →L[ℂ] ℂ × ℂ := mfderiv J K (leaf L b y) s
    D X = v ∧ (∀ w : ℂ, Square.totalForm ![X,(0,w)] = 0) ↔ X = T v := by
  dsimp only
  rw [Square.horizontal_iff,(project_derivative L b _).mfderiv,
    (leaf_derivative L b _ _).mfderiv]
  change X.1 = v ∧ X.2 = 0 ↔ X = (v,0)
  rw [Prod.ext_iff]

theorem horizontal_area (s y : ℂ) (v w : ℂ) :
    let T : ℂ →L[ℂ] ℂ × ℂ := mfderiv J K (leaf L b y) s
    Square.totalForm ![T v,T w] = 0 := by
  dsimp only
  rw [(leaf_derivative L b _ _).mfderiv,Square.total_eval]
  change Square.area 0 0 = 0
  simp [Square.area]

theorem noncompact_fiber (x : Base L) : ¬ IsCompact ((project L b) ⁻¹' {x}) := by
  intro h
  have hk := h.image (trivialization L b).continuous.snd
  have he : (fun p ↦ (trivialization L b p).2) '' (project L b ⁻¹' {x}) = univ := by
    apply Set.eq_univ_of_forall
    intro y
    refine ⟨(trivialization L b).symm (x,y),?_,?_⟩
    · change project L b _ = x
      simp [project]
    · simp
  change IsCompact ((fun p ↦ (trivialization L b p).2) '' (project L b ⁻¹' {x})) at hk
  rw [he] at hk
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) (isCompact_univ_iff.mp hk)

theorem not_proper : ¬ IsProperMap (project L b) :=
  fun h ↦ noncompact_fiber L b 0 (h.isCompact_preimage isCompact_singleton)

/-- Fiber transition maps have linear part one and constant translation part. -/
theorem affine_transition (s t : ℂ) (p : ℂ × ℂ)
    (h : p ∈ ((spaceChart L b s).symm.trans (spaceChart L b t)).source) :
    ∃ n : ℤ × ℤ, ((spaceChart L b s).symm.trans (spaceChart L b t)) =ᶠ[𝓝 p]
      fun v ↦ (v.1 + shift L n, v.2 - Translations.period b n) := by
  have ht : quotient L b p ∈ (spaceChart L b t).source := h.2
  obtain ⟨c,hc⟩ := translated L b t p ht
  have he : quotient L b (p+c) = quotient L b p := by
    rw [← hc.eq_of_nhds]
    exact spaceChart_right L b t ht
  have he' : fiber L b (p.1 + c.1) (p.2 + c.2) = fiber L b p.1 p.2 := he
  obtain ⟨n,h₁,h₂⟩ := (orbit_iff L b _ _ _ _).mp he'
  have e₁ := add_left_cancel h₁
  have e₂ : c.2 = -Translations.period b n := by
    apply eq_neg_of_add_eq_zero_left
    exact add_left_cancel (by rw [← add_assoc,← h₂,add_zero] :
      p.2 + (c.2 + Translations.period b n) = p.2 + 0)
  refine ⟨n,?_⟩
  filter_upwards [hc] with v hv
  change spaceChart L b t (quotient L b v) = _
  rw [hv]
  exact Prod.ext (congrArg (v.1 + ·) e₁) (congrArg (v.2 + ·) e₂)

open Linearization.RealChart

def connection : ℂ × ℂ → ℂ →L[ℝ] ℂ := 0

theorem curvature_zero (v w : ℂ → ℂ) (p : ℂ × ℂ) :
    curvature connection v w p = 0 := by
  have e (u : ℂ → ℂ) : lift connection u = fun _ ↦ 0 := rfl
  rw [curvature,e,e,e]
  simp

/-- Real form used in Example 4.21. Its members are actual fiber vector fields. -/
def realForm : Submodule ℝ (ℂ → ℂ) := ⊥

theorem field_zero (X : realForm) : X.val = 0 := X.property

def theta : ℂ →ₗ[ℂ] (ℂ → ℂ) := 0

theorem higgs_zero (v w : ℂ) :
    Differentiable ℂ (theta v) ∧
    VectorField.lieBracket ℂ (theta v) (theta w) = 0 ∧
    VectorField.lieBracket ℂ (theta v) (fun y ↦ -star (theta w y)) = 0 := by
  refine ⟨differentiable_const _,?_⟩
  constructor <;> funext z <;> simp [theta,VectorField.lieBracket]

def comoment : realForm →ₗ[ℝ] (ℂ → ℝ) := 0

theorem comoment_equation (X : realForm) (y v : ℂ) :
    ContDiff ℝ ∞ (comoment X) ∧
    fderiv ℝ (comoment X) y v = -Square.areaForm ![X.val y,v] := by
  refine ⟨contDiff_const,?_⟩
  rw [Square.areaForm_apply,field_zero]
  simp [comoment,Square.area]

theorem comoment_equivariant (X Y : realForm) :
    ∃ Z : realForm, Z.val = VectorField.lieBracket ℝ X.val Y.val ∧
      ∀ y, comoment Z y = Square.areaForm ![X.val y,Y.val y] := by
  refine ⟨0,?_,?_⟩
  · rw [field_zero X,field_zero Y]
    funext y
    simp [VectorField.lieBracket]
  · intro y
    rw [field_zero X,field_zero Y,Square.areaForm_apply]
    simp [Square.area,comoment]

def horizontalField (V : ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (V p.1,0)

def verticalField (X : ℂ → realForm) (p : ℂ × ℂ) : ℂ × ℂ := (0,(X p.1).val p.2)

theorem comoment_parallel (V : ℂ → ℂ) (X : ℂ → realForm) :
    ∃ Y : ℂ → realForm,
      verticalField Y = VectorField.lieBracket ℝ (horizontalField V) (verticalField X) ∧
      ∀ p : ℂ × ℂ, fderiv ℝ (fun q : ℂ × ℂ ↦ comoment (X q.1) q.2) p (horizontalField V p) =
        comoment (Y p.1) p.2 := by
  have e (U : ℂ → realForm) : verticalField U = fun _ ↦ 0 := by
    funext p
    simp [verticalField,field_zero]
  refine ⟨0,?_,?_⟩
  · rw [e,e]
    funext p
    simp [VectorField.lieBracket]
  · intro p
    simp [comoment]

theorem global_comoment (X : Base L → realForm) :
    ∃ U : Space L b → ℝ, ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℝ) ∞ U ∧
      ∀ s y, U (fiber L b s y) = comoment (X (projection L s)) y :=
  ⟨fun _ ↦ 0,contMDiff_const,fun _ _ ↦ rfl⟩

theorem minimal_coupling (s y : ℂ) (v w : ℂ → ℂ) :
    let H : ℂ →L[ℂ] ℂ × ℂ := mfderiv J K (leaf L b y) s
    ∃ F : realForm, (∀ z, F.val z = curvature connection v w (s,z)) ∧
      Square.totalForm ![H (v s),H (w s)] = -comoment F y + 0 := by
  refine ⟨0,fun _ ↦ (curvature_zero _ _ _).symm,?_⟩
  rw [horizontal_area]
  simp [comoment]

local notation "R" => 𝓘(ℝ,ℂ × ℂ)

theorem quotient_real (p : ℂ × ℂ) :
    HasMFDerivAt R R (quotient L b) p (ContinuousLinearMap.id ℝ (ℂ × ℂ)) := by
  let u := ((covering L).surjective (project L b (quotient L b p))).choose
  have hp : quotient L b p ∈ (spaceChart L b u).source := mem_chart_source _ _
  obtain ⟨c,hc⟩ := translated L b u p hp
  exact ⟨(continuous_quotient L b).continuousAt,
    (((hasFDerivAt_id p).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩

/-- A curve on the base covering plane lifts with constant fiber coordinate. -/
theorem parallel_lift {γ : ℝ → ℂ} {t : ℝ} {v : ℂ} (hγ : HasDerivAt γ v t) (y : ℂ) :
    let δ := fun r ↦ leaf L b y (γ r)
    let A : ℝ →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ,ℝ) R δ t
    project L b (δ t) = projection L (γ t) ∧ A 1 = (v,0) ∧
      ∀ w : ℂ, Square.totalForm ![A 1,(0,w)] = 0 := by
  have hp := hγ.hasFDerivAt.prodMk (hasFDerivAt_const y t)
  have hd := (quotient_real L b (γ t,y)).comp t hp.hasMFDerivAt
  have he : (mfderiv 𝓘(ℝ,ℝ) R (fun r ↦ leaf L b y (γ r)) t : ℝ →L[ℝ] ℂ × ℂ) (1:ℝ) = (v,0) := by
    have ha : (mfderiv 𝓘(ℝ,ℝ) R (fun r ↦ leaf L b y (γ r)) t : ℝ →L[ℝ] ℂ × ℂ) =
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).prod 0 := hd.mfderiv
    exact (congrArg (fun A : ℝ →L[ℝ] ℂ × ℂ ↦ A 1) ha).trans
      (Prod.ext (one_smul ℝ v) rfl)
  dsimp only
  refine ⟨project_fiber L b _ _,he,?_⟩
  exact (Square.horizontal_iff _).mpr (congrArg Prod.snd he)

def periodPath (s : ℂ) (n : ℤ × ℤ) (t : ℝ) : ℂ := s + t • shift L n

theorem period_transport (s y : ℂ) (n : ℤ × ℤ) :
    let γ := periodPath L s n
    let δ := fun t ↦ leaf L b y (γ t)
    projection L (γ 1) = projection L (γ 0) ∧ δ 0 = fiber L b s y ∧
      δ 1 = fiber L b s (y + Translations.period b n) ∧
      ∀ t : ℝ, project L b (δ t) = projection L (γ t) ∧
        (mfderiv 𝓘(ℝ,ℝ) R δ t : ℝ →L[ℝ] ℂ × ℂ) (1:ℝ) = (shift L n,0) := by
  have hd (t : ℝ) : HasDerivAt (periodPath L s n) (shift L n) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (shift L n)).const_add s
  dsimp only
  refine ⟨?_,?_,?_,fun t ↦ ⟨(parallel_lift L b (hd t) y).1,(parallel_lift L b (hd t) y).2.1⟩⟩
  · rw [periodPath,periodPath,one_smul,zero_smul,add_zero,map_add,shift_zero,add_zero]
  · simp [periodPath,leaf]
  · rw [periodPath,one_smul]
    exact monodromy L b s y n

theorem transport_isometry (c : ℂ) :
    Isometry (fun y : ℂ ↦ y + c) ∧ Differentiable ℂ (fun y : ℂ ↦ y + c) ∧
    ∀ y v w : ℂ,
      let A := fderiv ℝ (fun t ↦ t + c) y
      Square.areaForm ![A v,A w] = Square.areaForm ![v,w] := by
  refine ⟨isometry_add_right c,fun y ↦
    (Translations.holomorphic_translation c y).differentiableAt,?_⟩
  intro y v w
  dsimp only
  rw [Square.areaForm_apply,Square.areaForm_apply]
  exact Translations.translation_preserves_area c y v w

theorem parameter_integer (hb : b ≠ 0) :
    ∃ e : ℤ ≃+ (Translations.period b).range, ∀ n, (e n).val = n • b := by
  let j : ℤ →+ (Translations.period b).range := {
    toFun n := ⟨n • b,⟨(n,0),rfl⟩⟩
    map_zero' := Subtype.ext (zero_zsmul _)
    map_add' m n := Subtype.ext (add_zsmul b m n) }
  have hi : Function.Injective j := by
    intro m n h
    have he : m • b = n • b := congrArg Subtype.val h
    simp only [zsmul_eq_mul] at he
    exact Int.cast_injective (mul_right_cancel₀ hb he)
  have hs : Function.Surjective j := by
    rintro ⟨y,⟨n,rfl⟩⟩
    exact ⟨n.1,Subtype.ext rfl⟩
  exact ⟨AddEquiv.ofBijective j ⟨hi,hs⟩,fun _ ↦ rfl⟩

theorem global_example421 (hb : b ≠ 0) :
    MDifferentiable K J (project L b) ∧ ¬ IsProperMap (project L b) ∧
    (∀ s : ℂ, MDifferentiable J K (fiber L b s)) ∧
    (∀ y : ℂ, MDifferentiable J K (leaf L b y)) ∧
    (∀ s y n, leaf L b y (s + shift L n) = fiber L b s (y + Translations.period b n)) ∧
    (∀ v w p, curvature connection v w p = 0) ∧
    Translations.algebraicClosure (range (Translations.period b)) = univ ∧
    Translations.shear b ≠ 1 ∧
    (∀ z ∈ Translations.algebraicClosure (range (Translations.period b)),
      (Translations.shear z - 1)^2 = 0) ∧
    ∀ A B : Set ℂ, Translations.algebraicClosure A = A → Translations.algebraicClosure B = B →
      A ∪ B = Translations.algebraicClosure (range (Translations.period b)) →
      A = univ ∨ B = univ :=
  ⟨fun x ↦ (project_derivative L b x).mdifferentiableAt,not_proper L b,
    fun s y ↦ (fiber_derivative L b s y).mdifferentiableAt,
    fun y s ↦ (leaf_derivative L b y s).mdifferentiableAt,
    monodromy L b,curvature_zero,Translations.affine_line_translation hb⟩

/-- All holomorphic isometries of the affine fiber. -/
theorem classify (f : ℂ → ℂ) :
    Differentiable ℂ f ∧ Isometry f ↔
      ∃ c d : ℂ, ‖c‖ = 1 ∧ ∀ z, f z = c * z + d := by
  constructor
  · rintro ⟨hf,hi⟩
    have hb : Bornology.IsBounded (range (deriv f)) := by
      apply (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mpr
      refine ⟨1,?_⟩
      rintro _ ⟨z,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact norm_deriv_le_of_lipschitz hi.lipschitzWith
    have hd : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
    let c := deriv f 0
    have hc (z : ℂ) : deriv f z = c := hd.apply_eq_apply_of_bounded hb z 0
    let g := fun z ↦ f z - c*z
    have hg (z : ℂ) : HasDerivAt g 0 z := by
      have he := (hf z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul c)
      rw [hc,mul_one,sub_self] at he
      exact he
    have he (z : ℂ) : f z = c*z + f 0 := by
      have h := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
        (fun t ↦ (hg t).deriv) z 0
      simp only [g,mul_zero,sub_zero] at h
      exact sub_eq_iff_eq_add'.mp h
    refine ⟨c,f 0,?_,he⟩
    simpa only [he 1,mul_one,dist_eq_norm,add_sub_cancel_right,sub_zero,norm_one]
      using hi.dist_eq 1 0
  · rintro ⟨c,d,hc,hf⟩
    rw [show f = fun z ↦ c*z+d from funext hf]
    refine ⟨by fun_prop,Isometry.of_dist_eq ?_⟩
    intro z w
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul,hc,one_mul]

end NonlinearBKNMorphism.Examples.EllipticSections.Affine
