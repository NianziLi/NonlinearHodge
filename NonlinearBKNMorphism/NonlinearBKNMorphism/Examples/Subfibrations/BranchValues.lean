import Mathlib.Topology.Separation.Connected
import NonlinearBKNMorphism.Examples.Subfibrations.CriticalLocus
import NonlinearBKNMorphism.Examples.Subfibrations.CoveringDegree

/-!
# Branch values and degree of a holomorphic map of compact curves

The branch locus in the base is finite. Away from these values one
has a covering. If the regular locus is connected, a branch value is
characterized by a strict loss of distinct points of its fiber.
-/

open Set Filter Topology
open scoped Manifold
namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] {π : M → S}

def curveBranchValues (π : M → S) : Set S :=
  π '' {x : M | mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x = 0}

omit [IsManifold 𝓘(ℂ,ℂ) 1 M] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem curveBranchValues_iff (s : S) :
    s ∉ curveBranchValues π ↔
      ∀ x : M, π x = s → mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0 := by
  constructor
  · exact fun h x hx he => h ⟨x,he,hx⟩
  · rintro h ⟨x,hx,he⟩
    exact h x he hx

variable [T2Space M] [CompactSpace M] [T2Space S]

theorem covering_regular_values (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) :
    IsCoveringMapOn π (curveBranchValues π)ᶜ :=
  (curve_covering_iff hπ _).mpr fun x hx => (curveBranchValues_iff _).mp hx x rfl

theorem curveBranchValues_eq_empty_iff (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) :
    curveBranchValues π = ∅ ↔ IsCoveringMap π := by
  rw [← curve_unramified_iff_covering hπ]
  constructor
  · intro h x
    exact (curveBranchValues_iff _).mp (by rw [h]; exact notMem_empty _) x rfl
  · intro h
    exact eq_empty_iff_forall_notMem.mpr fun s => (curveBranchValues_iff s).mpr fun x _ => h x

variable [ConnectedSpace M]

theorem finite_branch_values (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    (curveBranchValues π).Finite :=
  (finite_critical_points hπ hne).image π

variable [ConnectedSpace S]

theorem dense_regular_values (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    Dense (curveBranchValues π)ᶜ := by
  obtain ⟨a,b,hab⟩ := hne
  let _ : Nontrivial S := ⟨π a,π b,hab⟩
  intro s
  have hF := finite_branch_values hπ ⟨a,b,hab⟩
  rw [mem_closure_iff]
  intro U ho hs
  have hm : s ∈ (curveBranchValues π \ {s})ᶜ := fun h => h.2 rfl
  have he : ∀ᶠ t in 𝓝[≠] s, t ∈ U ∩ (curveBranchValues π)ᶜ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs),
      mem_nhdsWithin_of_mem_nhds ((hF.sdiff.isClosed.isOpen_compl).mem_nhds hm)] with t ht hu hf
    exact ⟨hu,fun h => hf ⟨h,ht⟩⟩
  exact he.exists

/-- The degree counted over regular values. On a branch fiber the
number of distinct points is strictly smaller. -/
theorem sheets_at_regular_value (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) (hr : IsPreconnected (curveBranchValues π)ᶜ)
    {r : S} (hreg : r ∉ curveBranchValues π) :
    0 < curveSheets π r ∧
    (∀ s : S, curveSheets π s ≤ curveSheets π r) ∧
    (∀ s : S, curveSheets π s = curveSheets π r ↔ s ∉ curveBranchValues π) := by
  obtain ⟨hop,hsur,hfin⟩ := finite_curve_map hπ hne
  have he {s : S} (hs : s ∉ curveBranchValues π) : curveSheets π s = curveSheets π r :=
    sheets_constant (covering_regular_values hπ) hr hs hreg
  have hle (s : S) : curveSheets π s ≤ curveSheets π r := by
    obtain ⟨_,U,hs,ho,_,hu⟩ := sheets_nearby hop hfin s
    obtain ⟨t,hr',ht⟩ := (dense_regular_values hπ hne).exists_mem_open ho ⟨s,hs⟩
    exact (hu t ht).1.trans_eq (he hr')
  refine ⟨?_,hle,?_⟩
  · obtain ⟨a,ha⟩ := hsur r
    exact Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨a,ha⟩,(hfin r).to_subtype⟩)
  · intro s
    refine ⟨fun h => ?_,he⟩
    have hl := local_homeomorph_of_sheets_le hπ.continuous hop hfin s
      (Eventually.of_forall fun t => (hle t).trans_eq h.symm)
    exact (curveBranchValues_iff s).mpr fun x hx => (unramified_iff_local hπ x).mpr
      (hl.mono (singleton_subset_iff.mpr hx))

end NonlinearBKNMorphism.Subexamples.MultiSection
