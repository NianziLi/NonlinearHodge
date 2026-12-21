import NonlinearBKNMorphism.Geometry.Subfibrations.Completeness
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded holomorphic coordinates along finite fibers

For the ramified case of Lemma 5.3, use disjoint chart neighborhoods
of the points of a finite fiber. The chart values can be translated
independently on those neighborhoods. Properness allows shrinking on
the base, and injectivity of the resulting differential comes from the
charts alone, even where the projection is ramified.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace NonlinearBKNMorphism.Subfibrations

section Finite

variable {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]

/-- A bounded local holomorphic immersion on an open part of the source.
The function is extended by arbitrary values away from that open set. -/
structure HolomorphicCoordinates (D E : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ChartedSpace D T] (U : Set T) where
  h : T → E
  bounded : ∀ x ∈ U, ‖h x‖ < 1
  hol : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ h U
  smooth : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ h U
  inj : ∀ x ∈ U, Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x)
  complex : ∀ x ∈ U, ∀ v : D, mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x (Complex.I • v) =
    (Complex.I • (show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x v) : E)

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ChartedSpace D T]

def HolomorphicCoordinates.restrict {U V : Set T} (c : HolomorphicCoordinates D E U)
    (hV : V ⊆ U) : HolomorphicCoordinates D E V where
  h := c.h
  bounded x hx := c.bounded x (hV hx)
  hol := c.hol.mono hV
  smooth := c.smooth.mono hV
  inj x hx := c.inj x (hV hx)
  complex x hx := c.complex x (hV hx)

variable [IsManifold 𝓘(ℂ,D) ∞ T] [IsManifold 𝓘(ℝ,D) ∞ T]

omit [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [IsManifold 𝓘(ℂ,D) ∞ T] in
private theorem change_injective {x y : T} (hy : y ∈ (chartAt D x).source) :
    Function.Injective (tangentCoordChange 𝓘(ℝ,D) y x y) := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ,D) x).source := by simpa using hy
  have hy₀ : y ∈ (extChartAt 𝓘(ℝ,D) y).source := mem_extChartAt_source _
  have hi : Function.LeftInverse (tangentCoordChange 𝓘(ℝ,D) x y y)
      (tangentCoordChange 𝓘(ℝ,D) y x y) := by
    intro v
    rw [tangentCoordChange_comp ⟨⟨hy₀,hy'⟩,hy₀⟩, tangentCoordChange_self hy₀]
  exact hi.injective

private theorem change_complex {x y : T} (hy : y ∈ (chartAt D x).source) (v : D) :
    tangentCoordChange 𝓘(ℝ,D) y x y (Complex.I • v) =
    Complex.I • tangentCoordChange 𝓘(ℝ,D) y x y v := by
  let c := chartAt D y
  let d := chartAt D x
  have hc : y ∈ c.source := mem_chart_source _ _
  have hf : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ c.symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have hh : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ d (c.symm (c y)) := by
    rw [c.left_inv hc]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
  have h := (contMDiffAt_iff_contDiffAt.mp (hh.comp (c y) hf)).differentiableAt (by simp)
  change fderivWithin ℝ (d ∘ c.symm) (range (id : D → D)) (c y) (Complex.I • v) =
    Complex.I • fderivWithin ℝ (d ∘ c.symm) (range (id : D → D)) (c y) v
  rw [range_id, fderivWithin_univ, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (d ∘ c.symm) (c y)) _ _

variable (e : D ≃L[ℂ] E)

include e

/-- The derivative in a translated holomorphic chart is injective even
when the base derivative at this point vanishes. -/
private theorem translated_chart {x y : T} (hy : y ∈ (chartAt D x).source)
    {h : T → E} (he : h =ᶠ[𝓝 y] fun z => e (chartAt D x z) - e (chartAt D x x)) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ h y ∧ ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ h y ∧
    Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h y) ∧
    ∀ v : D, mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h y (Complex.I • v) =
      (Complex.I • (show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h y v) : E) := by
  let c := chartAt D x
  let f := fun v => e v - e (c x)
  have hf : ContDiff ℂ ∞ f := e.contDiff.sub contDiff_const
  have hg : ContDiff ℝ ∞ f := (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.sub contDiff_const
  have hc : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hd : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  refine ⟨((hf.contMDiff (c y)).comp y hc).congr_of_eventuallyEq he,
    ((hg.contMDiff (c y)).comp y hd).congr_of_eventuallyEq he, ?_⟩
  have he' : h =ᶠ[𝓝 y] f ∘ c := he
  have df : HasFDerivAt f (e.toContinuousLinearMap.restrictScalars ℝ) (c y) :=
    (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.sub_const _
  have eq (v : D) : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h y v =
      e (tangentCoordChange 𝓘(ℝ,D) y x y v) := by
    rw [he'.mfderiv_eq, mfderiv_comp y ((hg.contMDiff (c y)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, df.fderiv,
      mfderiv_chartAt_eq_tangentCoordChange hy]
    rfl
  constructor
  · intro u v huv
    exact change_injective hy (e.injective ((eq u).symm.trans (huv.trans (eq v))))
  · intro v
    rw [eq, eq, change_complex hy, map_smul]

variable [T2Space T]

/-- Disjoint translated coordinate charts on a neighborhood of a finite
set. All their centers have the same coordinate value zero. -/
theorem finite_set_coordinates {A : Set T} (fin : A.Finite) :
    ∃ W : Set T, IsOpen W ∧ A ⊆ W ∧
      ∃ c : HolomorphicCoordinates D E W, ∀ y ∈ A, c.h y = 0 := by
  classical
  obtain ⟨V,hV,disj⟩ := fin.t2_separation
  let f (x : T) (y : T) := e (chartAt D x y) - e (chartAt D x x)
  let U (x : A) := V x ∩ ((chartAt D x.val).source ∩ {y | ‖f x y‖ < 1})
  have op (x : A) : IsOpen (U x) := by
    refine (hV x).2.inter ((chartAt D x.val).isOpen_inter_preimage
      (s := {v | ‖e v - e (chartAt D x.val x)‖ < 1}) ?_)
    exact isOpen_lt (e.continuous.sub continuous_const).norm continuous_const
  have center (x : A) : x.val ∈ U x :=
    ⟨(hV x).1, mem_chart_source D x.val, by simp [f]⟩
  let W := ⋃ x, U x
  let h (z : T) := if hz : z ∈ W then f (mem_iUnion.mp hz).choose z else 0
  have val (x : A) (z : T) (hz : z ∈ U x) : h z = f x z := by
    have hw : z ∈ W := mem_iUnion_of_mem x hz
    have eq : (mem_iUnion.mp hw).choose = x := by
      by_contra hn
      exact disjoint_left.mp (disj (mem_iUnion.mp hw).choose.property x.property (fun h => hn (Subtype.ext h))) (mem_iUnion.mp hw).choose_spec.1 hz.1
    simp only [h, dite_eq_left hw, eq]
  have local_eq (x : A) (y : T) (hy : y ∈ U x) : h =ᶠ[𝓝 y] f x := by
    filter_upwards [(op x).mem_nhds hy] with z hz
    exact val x z hz
  have reg (y : T) (hy : y ∈ W) := translated_chart e (mem_iUnion.mp hy).choose_spec.2.1
    (local_eq (mem_iUnion.mp hy).choose y (mem_iUnion.mp hy).choose_spec)
  refine ⟨W, isOpen_iUnion op, fun y hy => mem_iUnion_of_mem ⟨y,hy⟩ (center ⟨y,hy⟩),
    ⟨h, ?_, fun y hy => (reg y hy).1.contMDiffWithinAt,
      fun y hy => (reg y hy).2.1.contMDiffWithinAt, fun y hy => (reg y hy).2.2.1,
      fun y hy => (reg y hy).2.2.2⟩, ?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp hy
    rw [val x y hx]
    exact hx.2.2
  · intro y hy
    change h y = 0
    rw [val ⟨y,hy⟩ y (center ⟨y,hy⟩)]
    simp [f]

/-- A finite map admits bounded holomorphic coordinates on the full
inverse image of a neighborhood of any base point. -/
theorem finite_coordinates (p : T → S) (hp : IsProperMap p) (s : S)
    (fin : (p ⁻¹' {s}).Finite) :
    ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ Nonempty (HolomorphicCoordinates D E (p ⁻¹' V)) := by
  obtain ⟨W,hW,hA,c,-⟩ := finite_set_coordinates e fin
  let V := (p '' Wᶜ)ᶜ
  have hs : s ∈ V := by
    rintro ⟨x,hx,rfl⟩
    exact hx (hA rfl)
  have sub : p ⁻¹' V ⊆ W := by
    intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩
  exact ⟨V,(hp.isClosedMap Wᶜ hW.isClosed_compl).isOpen_compl,hs,⟨c.restrict sub⟩⟩

end Finite

section Sheets

variable {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    {p : T → S} {U : Set S}

/-- Connected components of the preimage of a base neighborhood,
indexed by the sets themselves to avoid duplicate representatives. -/
abbrev Sheets (p : T → S) (U : Set S) :=
  {C : Set T // ∃ x ∈ p ⁻¹' U, C = connectedComponentIn (p ⁻¹' U) x}

omit [TopologicalSpace S] in
theorem sheet_subset (c : Sheets p U) : c.val ⊆ p ⁻¹' U := by
  obtain ⟨x,_,hx⟩ := c.property
  rw [hx]
  exact connectedComponentIn_subset _ _

omit [TopologicalSpace S] in
theorem sheet_eq (c : Sheets p U) {x : T} (hx : x ∈ c.val) :
    c.val = connectedComponentIn (p ⁻¹' U) x := by
  obtain ⟨z,_,hz⟩ := c.property
  rw [hz] at hx ⊢
  exact connectedComponentIn_eq hx

omit [TopologicalSpace S] in
theorem sheet_unique {c d : Sheets p U} {x : T} (hc : x ∈ c.val) (hd : x ∈ d.val) : c = d :=
  Subtype.ext ((sheet_eq c hc).trans (sheet_eq d hd).symm)

/-- The actual map on a single component, with target the open set downstairs. -/
def sheetProjection (c : Sheets p U) : ↥c.val → ↥U :=
  fun z => ⟨p z.val, sheet_subset c z.property⟩

def FiniteOnSheet (c : Sheets p U) : Prop :=
  IsProperMap (sheetProjection c) ∧ ∀ s : U, (sheetProjection c ⁻¹' {s}).Finite

/-- Local semi-finiteness as in Definition 5.1(b). There is no bound on
the number of sheets or on their individual finite degrees. -/
def LocallySemiFinite (p : T → S) : Prop :=
  ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧ ∀ c : Sheets p U, FiniteOnSheet c

/-- A globally proper map with finite fibers satisfies the sheetwise
hypothesis using the entire base as the neighborhood. -/
theorem locallySemiFinite_of_proper (hp : IsProperMap p) (fin : ∀ s : S, (p ⁻¹' {s}).Finite) :
    LocallySemiFinite p := by
  intro s
  refine ⟨univ,isOpen_univ,mem_univ _,fun c => ?_⟩
  have closed : IsClosed c.val := by
    obtain ⟨x,_,hx⟩ := c.property
    rw [hx, preimage_univ, connectedComponentIn_univ]
    exact isClosed_connectedComponent
  constructor
  · exact (Homeomorph.Set.univ S).symm.isProperMap.comp
      (hp.comp closed.isClosedEmbedding_subtypeVal.isProperMap)
  · intro z
    have h : ((Subtype.val : ↥c.val → T) ⁻¹' (p ⁻¹' {z.val})).Finite :=
      (fin z.val).preimage Subtype.val_injective.injOn
    refine h.subset ?_
    intro y hy
    change sheetProjection c y = z at hy
    exact congrArg Subtype.val hy

theorem sheet_open (D : Type*) [TopologicalSpace D] [LocallyConnectedSpace D] [ChartedSpace D T]
    (hp : Continuous p) (hU : IsOpen U) (c : Sheets p U) : IsOpen c.val := by
  have := ChartedSpace.locallyConnectedSpace D T
  obtain ⟨x,_,hx⟩ := c.property
  rw [hx]
  exact (hU.preimage hp).connectedComponentIn

/-- Around any point over U exactly one sheet occurs. -/
theorem sheets_eventually_unique (D : Type*) [TopologicalSpace D] [LocallyConnectedSpace D]
    [ChartedSpace D T] (hp : Continuous p) (hU : IsOpen U)
    (x : T) (hx : x ∈ p ⁻¹' U) :
    ∃ c : Sheets p U, ∀ᶠ y in 𝓝 x, ∀ d : Sheets p U, y ∈ d.val ↔ d = c := by
  let c : Sheets p U := ⟨connectedComponentIn (p ⁻¹' U) x, x, hx, rfl⟩
  have h : x ∈ c.val := mem_connectedComponentIn hx
  refine ⟨c, ?_⟩
  filter_upwards [(sheet_open D hp hU c).mem_nhds h] with y hy
  intro d
  exact ⟨fun hd => sheet_unique hd hy, fun eq => eq.symm ▸ hy⟩

/-- Sheetwise local finiteness on the preimage, stated on the subtype. -/
theorem sheets_locallyFinite (D : Type*) [TopologicalSpace D] [LocallyConnectedSpace D]
    [ChartedSpace D T] (hp : Continuous p) (hU : IsOpen U) :
    LocallyFinite (fun c : Sheets p U => (Subtype.val : (p ⁻¹' U) → T) ⁻¹' c.val) := by
  intro x
  obtain ⟨c,hc⟩ := sheets_eventually_unique D hp hU x.val x.property
  refine ⟨Subtype.val ⁻¹' {y | ∀ d : Sheets p U, y ∈ d.val ↔ d = c},
    continuous_subtype_val.continuousAt hc, (finite_singleton c).subset ?_⟩
  rintro d ⟨y,hy,hd⟩
  exact (hd d).mp hy

end Sheets

section Metric

variable {T S : Type*} [MetricSpace T] [MetricSpace S] {p : T → S}

theorem LocallySemiFinite.locallyProperOnSheets (h : LocallySemiFinite p) :
    LocallyProperOnSheets p := by
  intro s
  obtain ⟨U,hU,hs,hc⟩ := h s
  refine ⟨U,hU.mem_nhds hs,fun x hx => ?_⟩
  exact (hc ⟨connectedComponentIn (p ⁻¹' U) x,x,hx,rfl⟩).1

end Metric

section SheetCoordinates

variable {T S : Type*} [TopologicalSpace T] [T2Space T] [TopologicalSpace S]
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace D T]
    [IsManifold 𝓘(ℂ,D) ∞ T] [IsManifold 𝓘(ℝ,D) ∞ T] {p : T → S} {U : Set S}

/-- On a single proper, finite sheet the neighborhood V may depend on
the sheet. Points of the fiber in the sheet are all mapped to zero. -/
theorem sheet_coordinates_centered (e : D ≃L[ℂ] E) (hU : IsOpen U) (c : Sheets p U)
    (hc : FiniteOnSheet c) (s : S) (hs : s ∈ U) :
    ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧
      ∃ a : HolomorphicCoordinates D E (c.val ∩ p ⁻¹' V), ∀ y ∈ c.val, p y = s → a.h y = 0 := by
  let z : U := ⟨s,hs⟩
  obtain ⟨W,hW,hA,a,ha⟩ := finite_set_coordinates e
    ((hc.2 z).image (Subtype.val : ↥c.val → T))
  let B := (sheetProjection c '' ((Subtype.val : ↥c.val → T) ⁻¹' W)ᶜ)ᶜ
  have ho : IsOpen B := (hc.1.isClosedMap _ (hW.preimage continuous_subtype_val).isClosed_compl).isOpen_compl
  have hz : z ∈ B := by
    rintro ⟨y,hy,he⟩
    exact hy (hA ⟨y,he,rfl⟩)
  let V := (Subtype.val : U → S) '' B
  have sub : c.val ∩ p ⁻¹' V ⊆ W := by
    rintro y ⟨hy,b,hb,hby⟩
    by_contra hn
    exact hb ⟨⟨y,hy⟩,hn,Subtype.ext hby.symm⟩
  refine ⟨V,hU.isOpenMap_subtype_val B ho,⟨z,hz,rfl⟩,?_,a.restrict sub,?_⟩
  · rintro _ ⟨b,_,rfl⟩
    exact b.property
  · intro y hy he
    exact ha y ⟨⟨y,hy⟩,Subtype.ext he,rfl⟩

theorem sheet_coordinates (e : D ≃L[ℂ] E) (hU : IsOpen U) (c : Sheets p U)
    (hc : FiniteOnSheet c) (s : S) (hs : s ∈ U) :
    ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧
      Nonempty (HolomorphicCoordinates D E (c.val ∩ p ⁻¹' V)) := by
  obtain ⟨V,hV,hv,sub,a,_⟩ := sheet_coordinates_centered e hU c hc s hs
  exact ⟨V,hV,hv,sub,⟨a⟩⟩

end SheetCoordinates


section Extension

variable {T S : Type*} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {U : Set S}

/-- Coordinates on one component, extended to the entire inverse image
of V. The immersion condition is imposed on that component only. -/
structure SheetExtension (D E : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ChartedSpace D T]
    (c : Sheets p U) (V : Set S) where
  h : T → E
  bounded : ∀ x ∈ p ⁻¹' V, ‖h x‖ ≤ 1
  hol : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ h (p ⁻¹' V)
  smooth : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ h (p ⁻¹' V)
  inj : ∀ x ∈ c.val ∩ p ⁻¹' V, Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x)
  complex : ∀ x ∈ p ⁻¹' V, ∀ v : D, mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x (Complex.I • v) =
    (Complex.I • (show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x v) : E)

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace D T]

/-- Extension by zero on the other components is locally holomorphic
because the sheet is relatively clopen over the base neighborhood. -/
def HolomorphicCoordinates.extendSheet (hp : Continuous p) (hU : IsOpen U)
    {c : Sheets p U} {V : Set S} (hV : IsOpen V) (sub : V ⊆ U)
    (a : HolomorphicCoordinates D E (c.val ∩ p ⁻¹' V)) : SheetExtension D E c V := by
  let f := c.val.indicator a.h
  have hs := sheet_open D hp hU c
  have hw := hs.inter (hV.preimage hp)
  have within (x : T) (hx : x ∈ c.val) : f =ᶠ[𝓝 x] a.h := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have outside (x : T) (hx : x ∈ p ⁻¹' V) (hn : x ∉ c.val) :
      f =ᶠ[𝓝 x] (fun _ => 0) := by
    obtain ⟨d,hd⟩ := sheets_eventually_unique D hp hU x (sub hx)
    have hne : c ≠ d := fun h => hn ((hd.self_of_nhds c).mpr h)
    filter_upwards [hd] with y hy
    exact indicator_of_notMem (fun he => hne ((hy c).mp he)) _
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hi : x ∈ c.val
    · rw [(within x hi).self_of_nhds]
      exact (a.bounded x ⟨hi,hx⟩).le
    · rw [(outside x hx hi).self_of_nhds]
      simp
  · intro x hx
    by_cases hi : x ∈ c.val
    · exact ((a.hol.contMDiffAt (hw.mem_nhds ⟨hi,hx⟩)).congr_of_eventuallyEq
        (within x hi)).contMDiffWithinAt
    · exact (contMDiffAt_const.congr_of_eventuallyEq (outside x hx hi)).contMDiffWithinAt
  · intro x hx
    by_cases hi : x ∈ c.val
    · exact ((a.smooth.contMDiffAt (hw.mem_nhds ⟨hi,hx⟩)).congr_of_eventuallyEq
        (within x hi)).contMDiffWithinAt
    · exact (contMDiffAt_const.congr_of_eventuallyEq (outside x hx hi)).contMDiffWithinAt
  · intro x hx
    rw [(within x hx.1).mfderiv_eq]
    exact a.inj x hx
  · intro x hx v
    by_cases hi : x ∈ c.val
    · rw [(within x hi).mfderiv_eq]
      exact a.complex x ⟨hi,hx⟩ v
    · rw [(outside x hx hi).mfderiv_eq, mfderiv_const]
      exact (smul_zero Complex.I : Complex.I • (0 : E) = 0).symm

variable [T2Space T] [IsManifold 𝓘(ℂ,D) ∞ T] [IsManifold 𝓘(ℝ,D) ∞ T]

theorem sheet_extension (e : D ≃L[ℂ] E) (hp : Continuous p) (hU : IsOpen U)
    (c : Sheets p U) (hc : FiniteOnSheet c) (s : S) (hs : s ∈ U) :
    ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧ Nonempty (SheetExtension D E c V) := by
  obtain ⟨V,hV,hv,sub,⟨a⟩⟩ := sheet_coordinates e hU c hc s hs
  exact ⟨V,hV,hv,sub,⟨a.extendSheet hp hU hV sub⟩⟩

end Extension

end NonlinearBKNMorphism.Subfibrations
end
