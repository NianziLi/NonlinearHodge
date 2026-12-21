import NonlinearBKNMorphism.Examples.Subfibrations.EulerFaces

/-!
# Example 5.28, Euler formula for the fixed characteristics

Euler characteristics of the source and target are defined independently
of the map using nerves of finite covers with convex chart intersections.
Pulling back a disk cover adapted to the branch locus gives the precise
defect. This also identifies the difference of the two earlier Euclidean
cell counts with the same difference of the fixed characteristics.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold Classical

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    {A : CoreAtlas M} {B : CoreAtlas S} {π : M → S} {U : Set S} {s : S}

omit [TopologicalSpace S] in
private theorem sheet_count (D : Sheets A π U s) [Fintype (π ⁻¹' {s})] (hn : U.Nonempty)
    {L : Test M} (h : ∀ i, L (mark (D.v i)) = weight (D.v i)) :
    L (mark (π ⁻¹' U)) = curveSheets π s := by
  have he : mark (π ⁻¹' U) = ∑ i, mark (D.v i) := by
    ext x
    rw [Finset.sum_apply]
    by_cases hx : π x ∈ U
    · obtain ⟨i,hi⟩ := D.cover x hx
      rw [Finset.sum_eq_single i]
      · exact (mark_in (show x ∈ π ⁻¹' U from hx)).trans (mark_in hi).symm
      · exact fun j _ hj => mark_out (fun h => disjoint_left.mp (D.disjoint hj) h hi)
      · simp
    · rw [mark_out (show x ∉ π ⁻¹' U from hx)]
      exact (Finset.sum_eq_zero (fun i _ => mark_out (fun hi => hx (D.contains hi)))).symm
  have h₁ (i) : L (mark (D.v i)) = 1 := by
    have hm : (π '' D.v i).Nonempty := (D.maps i).symm ▸ hn
    rw [h,weight,ite_eq_left (image_nonempty.mp hm)]
  rw [he,map_sum]
  simp [h₁,curveSheets,Nat.card_eq_fintype_card]

variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M] [T2Space M] [CompactSpace M]

private theorem surface_test (ha : A.Preferred) {ι : Type*} [Finite ι]
    (V : ι → Set M) (hV : ∀ i, A.Good (V i)) :
    ∃ L : Test M, L (mark univ) = characteristic M ∧ ∀ i, L (mark (V i)) = weight (V i) := by
  obtain ⟨F,hf,hg,_⟩ := CoreAtlas.common ha ha
  let _ := Fintype.ofFinite ι
  let G := Finset.univ.image V
  have hg' : ∀ U ∈ G, A.Good U := by
    intro U h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hV i
  obtain ⟨L,hL⟩ := A.rule.test (F := meets F ∪ G) (fun U hu =>
    (Finset.mem_union.mp hu).elim (A.rule.good_meets hg U) (hg' U))
  refine ⟨L,?_,fun i => hL _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))⟩
  rw [compute ha hg hf,← hf]
  exact eval_total (fun U hu => hL _ (Finset.mem_union_left _ hu))

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [ConnectedSpace S]
    [ConnectedSpace M]

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [ConnectedSpace S] [ConnectedSpace M] in
private theorem face_test (hf : ∀ s, (π ⁻¹' {s}).Finite) (ha : A.Preferred)
    {F : Finset (Set S)}
    (h : ∀ U ∈ meets F, U.Nonempty → ∃ s : S, (∀ b ∈ curveBranchValues π, b ∈ U ↔ b = s) ∧
        Nonempty (Sheets A π U s)) :
    ∃ L : Test M, L (mark univ) = characteristic M ∧
      ∀ U ∈ meets F, U.Nonempty → ∃ s : S, (∀ b ∈ curveBranchValues π, b ∈ U ↔ b = s) ∧
        L (mark (π ⁻¹' U)) = curveSheets π s := by
  let I := {U : meets F // U.val.Nonempty}
  choose s hb hD using fun i : I => h i.val.val i.val.property i.property
  let D (i : I) := (hD i).some
  let _ (i : I) : Fintype (π ⁻¹' {s i}) := (hf _).fintype
  let J := Σ i : I, ↥(π ⁻¹' {s i})
  obtain ⟨L,hL,hle⟩ := surface_test ha (fun j : J => (D j.1).v j.2)
    (fun j => (D j.1).good j.2)
  refine ⟨L,hL,?_⟩
  intro U hu hn
  let i : I := ⟨⟨U,hu⟩,hn⟩
  exact ⟨s i,hb i,sheet_count (D i) hn (fun j => hle ⟨i,j⟩)⟩

private def pull (π : M → S) (L : Test M) : Test S :=
  L.comp (show (S → ℤ) →ₗ[ℤ] (M → ℤ) from
    { toFun := fun f => f ∘ π, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })

private def defect (π : M → S) [Fintype (curveBranchValues π)] : Test S :=
  ∑ b : curveBranchValues π,
    ((curveDegree π : ℤ) - curveSheets π b.val) • LinearMap.proj b.val

omit [CompactSpace M] [ConnectedSpace M] [ConnectedSpace S] [T2Space S] [T2Space M]
  [IsManifold 𝓘(ℂ,ℂ) 1 M] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
private theorem defect_eval [Fintype (curveBranchValues π)] (f : S → ℤ) :
    defect π f = ∑ b : curveBranchValues π, ((curveDegree π : ℤ) - curveSheets π b.val) * f b.val := by
  simp [defect, LinearMap.sum_apply]

private theorem defect_face (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y)
    [Fintype (curveBranchValues π)] (h : ∀ b ∈ curveBranchValues π, b ∈ U ↔ b = s) :
    defect π (mark U) = (curveDegree π : ℤ) - curveSheets π s := by
  rw [defect_eval]
  by_cases hs : s ∈ curveBranchValues π
  · rw [Finset.sum_eq_single (⟨s,hs⟩ : curveBranchValues π)]
    · simp [mark,(h s hs).mpr rfl]
    · intro b _ hb
      rw [mark_out (fun hu => hb (Subtype.ext ((h _ b.property).mp hu))),mul_zero]
    · simp
  · rw [((curve_degree_formula hπ hne).2.2.1 s).mpr hs, sub_self]
    exact Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _
      (mark_out (fun hu => hs (((h _ b.property).mp hu) ▸ b.property)))

variable [CompactSpace S]

/-- The degree times the Euler characteristic of the target minus that of
the source is the total drop in the number of distinct points in a fiber. -/
theorem formula (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    (curveDegree π : ℤ) * characteristic S - characteristic M = branchDeficit π := by
  obtain ⟨ho,_,hf⟩ := finite_curve_map hπ hne
  obtain ⟨D⟩ := disk_cover hπ hne preferred preferred
  obtain ⟨F,hf',hg,hfaces⟩ := D.cover_faces ho
  obtain ⟨L,hL,hl⟩ := face_test hf preferred hfaces
  obtain ⟨P,hP,hp⟩ := surface_test preferred (fun U : meets F => U.val)
    (fun U => (atlas S).rule.good_meets hg _ U.property)
  let _ : Fintype (curveBranchValues π) := (finite_branch_values hπ hne).fintype
  let K := (curveDegree π : ℤ) • P - defect π
  have h : ∀ U ∈ meets F, K (mark U) = pull π L (mark U) := by
    intro U hu
    by_cases hn : U.Nonempty
    · obtain ⟨s,hs,he⟩ := hl U hu hn
      have hp' : P (mark U) = 1 := (hp ⟨U,hu⟩).trans (ite_eq_left hn)
      change (curveDegree π : ℤ) * P (mark U) - defect π (mark U) = L (mark (π ⁻¹' U))
      rw [hp',defect_face hπ hne hs,he]
      ring
    · rw [not_nonempty_iff_eq_empty.mp hn,mark_empty,map_zero,map_zero]
  have H := agree_total h
  rw [hf'] at H
  have H₁ : pull π L (mark univ) = characteristic M := by
    change L (mark (π ⁻¹' (univ : Set S))) = _
    rwa [preimage_univ]
  rw [H₁] at H
  change (curveDegree π : ℤ) * P (mark univ) - defect π (mark univ) = _ at H
  rw [hP,defect_eval] at H
  rw [branchDeficit,finsum_eq_sum_of_fintype]
  simp only [mark, mem_univ, ite_true, mul_one] at H
  omega

/-- For every adapted Euclidean cell decomposition, the relative count
agrees with the difference of the fixed Euler characteristics. -/
theorem compare_cells {ι : Type*} [Fintype ι] {C : SurfaceCells S ι}
    {E : SurfaceCells M (C.Sheets π)} (h : C.Lifts π E)
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y)
    (had : C.Adapted (curveBranchValues π)ᶜ) :
    (curveDegree π : ℤ) * C.euler - E.euler =
      (curveDegree π : ℤ) * characteristic S - characteristic M :=
  (h.euler_difference hπ hne had).trans (formula hπ hne).symm

/-- The equality case detects the absence of ramification. -/
theorem criterion (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    characteristic M ≤ (curveDegree π : ℤ) * characteristic S ∧
    ((∀ x, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔
      characteristic M = (curveDegree π : ℤ) * characteristic S) ∧
    (IsCoveringMap π ↔ characteristic M = (curveDegree π : ℤ) * characteristic S) := by
  obtain ⟨_,C,_,_,E,_,he,_,hi,hc⟩ := curve_euler_528 hπ hne
  have h := formula hπ hne
  have heq : E.euler = (curveDegree π : ℤ) * C.euler ↔
      characteristic M = (curveDegree π : ℤ) * characteristic S := by omega
  exact ⟨sub_nonneg.mp (h.symm ▸ branchDeficit_nonneg hπ hne),hi.trans heq,hc.trans heq⟩

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
