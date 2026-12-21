import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.SetTheory.Cardinal.Finite
import NonlinearBKNMorphism.Examples.Subfibrations.RegularCover

/-!
# Counting sheets of a finite open map

Near any fiber the number of points can only increase. If it does not
increase, disjoint neighborhoods of points of that fiber are sheets of
a covering. In particular maximal fibers of a holomorphic map of
compact Riemann surfaces are exactly its unramified fibers once the
number of sheets over the regular locus is known.
-/

open Set Filter Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] {π : M → S}

/-- The number of distinct points over a value, without multiplicities. -/
noncomputable def curveSheets (π : M → S) (s : S) := Nat.card (π ⁻¹' {s})

theorem sheets_evenly_covered {s : S} (h : IsEvenlyCovered π s (π ⁻¹' {s})) :
    ∀ᶠ t in 𝓝 s, curveSheets π t = curveSheets π s := by
  obtain ⟨hd,U,hs,ho,hp,H,hH⟩ := h
  filter_upwards [ho.mem_nhds hs] with t ht
  have hh : IsEvenlyCovered π t (π ⁻¹' {s}) := ⟨hd,U,ht,ho,hp,H,hH⟩
  exact Nat.card_congr hh.fiberHomeomorph.symm.toEquiv

theorem sheets_constant {U : Set S} (h : IsCoveringMapOn π U)
    (hu : IsPreconnected U) {s t : S} (hs : s ∈ U) (ht : t ∈ U) :
    curveSheets π s = curveSheets π t := by
  have hl : IsLocallyConstant (fun y : U => curveSheets π y.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    exact continuous_subtype_val.continuousAt.eventually (sheets_evenly_covered (h _ y.property))
  let _ := isPreconnected_iff_preconnectedSpace.mp hu
  exact hl.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩

variable [T2Space M]

/-- Disjoint neighborhoods over a fiber each contribute at least one
point to nearby fibers. Equality makes the contribution unique. -/
theorem sheets_nearby (hop : IsOpenMap π) (hfin : ∀ s : S, (π ⁻¹' {s}).Finite) (s : S) :
    ∃ (V : M → Set M) (U : Set S), s ∈ U ∧ IsOpen U ∧ (∀ x, x ∈ V x ∧ IsOpen (V x)) ∧
      ∀ t ∈ U, curveSheets π s ≤ curveSheets π t ∧
        (curveSheets π t ≤ curveSheets π s → ∀ x : M, π x = s →
          ∀ a ∈ V x, ∀ b ∈ V x, π a = t → π b = t → a = b) := by
  obtain ⟨V,hV,hdis⟩ := (hfin s).t2_separation
  let U : Set S := ⋂ x : π ⁻¹' {s}, π '' V x.val
  let _ : Finite (π ⁻¹' {s}) := (hfin s).to_subtype
  have h₀ : s ∈ U := mem_iInter.mpr fun x => ⟨x.val,(hV x.val).1,x.property⟩
  have ho : IsOpen U := isOpen_iInter_of_finite fun x => hop _ (hV x.val).2
  refine ⟨V,U,h₀,ho,hV,?_⟩
  intro t ht
  let _ : Finite (π ⁻¹' {t}) := (hfin t).to_subtype
  have ex (x : π ⁻¹' {s}) : ∃ y : π ⁻¹' {t}, y.val ∈ V x.val := by
    obtain ⟨y,hy,he⟩ := mem_iInter.mp ht x
    exact ⟨⟨y,he⟩,hy⟩
  choose g hg using ex
  have same (x y : π ⁻¹' {s}) (h : (g y).val ∈ V x.val) : x = y := by
    apply Subtype.ext
    by_contra e
    exact Set.disjoint_left.mp (hdis x.property y.property e) h (hg y)
  have hinj : Function.Injective g := by
    intro x y e
    exact same x y (e ▸ hg x)
  refine ⟨Nat.card_le_card_of_injective g hinj,?_⟩
  intro hle x hx a ha b hb ea eb
  have hsur := (hinj.bijective_of_nat_card_le hle).surjective
  have lift (u : M) (hu : u ∈ V x) (eu : π u = t) : (g ⟨x,hx⟩).val = u := by
    obtain ⟨y,hy⟩ := hsur ⟨u,eu⟩
    have hxy : (⟨x,hx⟩ : π ⁻¹' {s}) = y := same _ y (by rw [hy]; exact hu)
    exact congrArg Subtype.val ((congrArg g hxy).trans hy)
  exact (lift a ha ea).symm.trans (lift b hb eb)

theorem local_homeomorph_of_sheets_le (hp : Continuous π) (hop : IsOpenMap π)
    (hfin : ∀ s : S, (π ⁻¹' {s}).Finite) (s : S)
    (h : ∀ᶠ t in 𝓝 s, curveSheets π t ≤ curveSheets π s) :
    IsLocalHomeomorphOn π (π ⁻¹' {s}) := by
  obtain ⟨V,U,hs,ho,hV,hU⟩ := sheets_nearby hop hfin s
  obtain ⟨W,hW,hw,hsw⟩ := mem_nhds_iff.mp h
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  let A := V x ∩ π ⁻¹' (U ∩ W)
  have ha : IsOpen A := (hV x).2.inter ((ho.inter hw).preimage hp)
  have hm : x ∈ A := ⟨(hV x).1,by rw [mem_preimage,show π x = s from hx]; exact ⟨hs,hsw⟩⟩
  refine ⟨A,ha.mem_nhds hm,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hp.comp continuous_subtype_val,?_,hop.comp ha.isOpenMap_subtype_val⟩⟩
  intro a b he
  apply Subtype.ext
  exact (hU _ a.property.2.1).2 (hW a.property.2.2) x hx _ a.property.1 _ b.property.1 rfl he.symm

end NonlinearBKNMorphism.Subexamples.MultiSection
