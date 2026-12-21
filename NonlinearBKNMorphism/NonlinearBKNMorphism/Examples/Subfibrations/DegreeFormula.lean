import NonlinearBKNMorphism.Examples.Subfibrations.BranchValues
import NonlinearBKNMorphism.Examples.Subfibrations.PuncturedCurve

/-!
# Degree and unramifiedness without Riemann–Hurwitz

The degree is the generic number of points in a fiber. Attainment of
the generic number is equivalent to being outside the branch locus. In
particular the projection is unramified precisely when the number is
constant.
-/

open Set
open scoped Manifold
namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {M S : Type*}

noncomputable def curveDegree (π : M → S) : ℕ := sSup (Set.range (curveSheets π))

variable [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [T2Space S] [ConnectedSpace S] {π : M → S}

theorem curve_degree_formula (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) :
    0 < curveDegree π ∧ (∀ s : S, curveSheets π s ≤ curveDegree π) ∧
    (∀ s : S, curveSheets π s = curveDegree π ↔ s ∉ curveBranchValues π) ∧
    (∀ s : S, curveSheets π s < curveDegree π ↔ s ∈ curveBranchValues π) := by
  have hr := connected_regular_curve (finite_branch_values hπ hne)
  obtain ⟨r,hr₀⟩ := hr.nonempty
  obtain ⟨hpos,hle,he⟩ := sheets_at_regular_value hπ hne hr.isPreconnected hr₀
  have hm : IsGreatest (Set.range (curveSheets π)) (curveSheets π r) :=
    ⟨⟨r,rfl⟩,by rintro _ ⟨s,rfl⟩; exact hle s⟩
  have hd : curveDegree π = curveSheets π r := hm.csSup_eq
  rw [hd]
  refine ⟨hpos,hle,he,fun s => ?_⟩
  rw [lt_iff_le_and_ne,ne_eq,he,not_not,and_iff_right (hle s)]

/-- Regular values form a connected dense open set. The restriction
of the map is a finite covering of the stated degree. -/
theorem curve_regular_covering (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) :
    let U := (curveBranchValues π)ᶜ
    IsOpen U ∧ Dense U ∧ IsConnected U ∧ IsCoveringMapOn π U ∧
    IsCoveringMap (U.restrictPreimage π) ∧
    ∀ s ∈ U, (π ⁻¹' {s}).Finite ∧ curveSheets π s = curveDegree π := by
  have hf := finite_branch_values hπ hne
  have hc := covering_regular_values hπ
  exact ⟨hf.isClosed.isOpen_compl, dense_regular_values hπ hne, connected_regular_curve hf, hc,
    hc.isCoveringMap_restrictPreimage,fun s hs =>
      ⟨(finite_curve_map hπ hne).2.2 s,((curve_degree_formula hπ hne).2.2.1 s).mpr hs⟩⟩

theorem curve_unramified_iff_degree (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) :
    (∀ x : M, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔
      ∀ s, curveSheets π s = curveDegree π := by
  rw [curve_unramified_iff_covering hπ, ← curveBranchValues_eq_empty_iff hπ,
    eq_empty_iff_forall_notMem]
  exact forall_congr' (fun s => ((curve_degree_formula hπ hne).2.2.1 s).symm)

end NonlinearBKNMorphism.Subexamples.MultiSection
