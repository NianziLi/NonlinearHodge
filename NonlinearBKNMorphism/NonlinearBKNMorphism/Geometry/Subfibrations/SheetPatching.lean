import NonlinearBKNMorphism.Geometry.Subfibrations.FormPatching
import NonlinearBKNMorphism.Geometry.Subfibrations.FiniteCoordinates

/-!
# Two partitions for locally semi-finite maps

First fix a base cutoff whose support stays inside a neighborhood of
finiteness on each component. Each component admits its own refinement
of that support. The resulting forms agree with zero off the support,
whereas over the neighborhood each point lies in a unique open sheet.
This gives a smooth closed correction without any uniformity assumption
on the radii of the different refinements.
-/

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations.Ramification

variable {D B S T : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace T] [ChartedSpace D T]
    {I : AlmostComplex D T} {H : TwoForm D T}
    {U : Set S} {p : T → S} {w : S → ℝ}

theorem sheet_glue (hp : Continuous p) (hU : IsOpen U)
    (hs : tsupport w ⊆ U)
    (hsheet : ∀ c : Sheets p U, ∃ F, Correction I H p w c.val F) :
    ∃ F, Correction I H p w univ F := by
  classical
  choose A hA using hsheet
  let F : TwoForm D T := fun x =>
    if hx : ∃ c : Sheets p U, x ∈ c.val then A hx.choose x else 0
  have vanish (x) (hx : p x ∉ tsupport w) : F x = 0 := by
    dsimp only [F]
    split
    · exact (hA _).vanish _ hx
    · rfl
  have loc (x : T) (hx : p x ∈ U) :
      ∃ c : Sheets p U, x ∈ c.val ∧ ∀ᶠ y in 𝓝 x, F y = A c y := by
    obtain ⟨c,hc⟩ := sheets_eventually_unique D hp hU x hx
    refine ⟨c, (hc.self_of_nhds c).2 rfl, ?_⟩
    filter_upwards [hc] with y hy
    have h : ∃ d : Sheets p U, y ∈ d.val := ⟨c, (hy c).2 rfl⟩
    dsimp only [F]
    rw [dite_eq_left h, (hy h.choose).1 h.choose_spec]
  refine ⟨F, ⟨regular_local ?_, vanish, ?_⟩⟩
  · intro x
    by_cases hx : p x ∈ U
    · obtain ⟨c, _, hc⟩ := loc x hx
      exact ⟨A c, (hA c).toRegular, hc⟩
    · refine ⟨0, regular_zero, ?_⟩
      have hn := (isClosed_tsupport w).isOpen_compl.mem_nhds (mt (@hs (p x)) hx)
      filter_upwards [hp.continuousAt.preimage_mem_nhds hn] with y hy
      exact vanish y hy
  · intro z
    by_cases hx : p z.1 ∈ U
    · obtain ⟨c, hc, he⟩ := loc z.1 hx
      have eq : diagonal I F z = diagonal I (A c) z := by
        unfold diagonal
        rw [he.self_of_nhds]
      rw [eq]
      exact ⟨((hA c).bound z).1, fun _ => ((hA c).bound z).2 hc⟩
    · have hn : p z.1 ∉ tsupport w := fun h => hx (hs h)
      have hz : w (p z.1) = 0 := by
        by_contra h
        exact hn (subset_tsupport w h)
      simp [diagonal, vanish _ hn, hz]

variable [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S] [T2Space S] [SigmaCompactSpace S]

/-- One component may require many local coordinate systems over the
support of a fixed base weight. -/
theorem sheet_refine (hp : Continuous p) (c : Sheets p U)
    (hw : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ w) (hk : HasCompactSupport w)
    (hwU : tsupport w ⊆ U) (hn : ∀ s, 0 ≤ w s) (hle : ∀ s, w s ≤ 1)
    (hloc : ∀ s ∈ U, ∃ V : Set S, IsOpen V ∧ s ∈ V ∧
      ∀ r : S → ℝ, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r → HasCompactSupport r →
      tsupport r ⊆ V → (∀ y, 0 ≤ r y) → (∀ y, r y ≤ 1) →
      ∃ F, Correction I H p r c.val F) :
    ∃ F, Correction I H p w c.val F := by
  have h (x : ↥(tsupport w)) := hloc x.val (hwU x.property)
  choose V op mem make using h
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B)
    (isClosed_tsupport w) V op (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩)
  have pieces (i : ↥(tsupport w)) :
      ∃ F, Correction I H p (fun s => w s * ρ i s) c.val F := by
    refine make i _ (hw.mul (ρ i).contMDiff) ?_
      (tsupport_mul_subset_right.trans (hρ i)) (fun x => mul_nonneg (hn x) (ρ.nonneg i x))
      (fun x => (mul_le_of_le_one_right (hn x) (ρ.le_one i x)).trans (hle x))
    exact IsCompact.of_isClosed_subset hk (isClosed_tsupport _) tsupport_mul_subset_left
  choose A hA using pieces
  exact patch hp Subset.rfl ρ A hA

/-- A local construction on each sheet gives a global correction whose
loss is bounded by a single copy of the pullback. -/
theorem global_correction (hp : Continuous p) (hf : LocallySemiFinite p)
    (hloc : ∀ U : Set S, IsOpen U → ∀ c : Sheets p U, FiniteOnSheet c →
      ∀ s ∈ U, ∃ V : Set S, IsOpen V ∧ s ∈ V ∧
      ∀ r : S → ℝ, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r → HasCompactSupport r →
      tsupport r ⊆ V → (∀ y, 0 ≤ r y) → (∀ y, r y ≤ 1) →
      ∃ F, Correction I H p r c.val F) :
    ∃ F, Correction I H p (fun _ => 1) univ F := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace B S
  choose U op mem fin using hf
  choose K hk hm sub using (fun s => exists_compact_subset (op s) (mem s))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B)
    isClosed_univ (fun s => interior (K s)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, hm x⟩)
  have pieces (i : S) : ∃ F, Correction I H p (fun s => 1 * ρ i s) univ F := by
    simp only [one_mul]
    have subK : tsupport (ρ i) ⊆ K i := (hρ i).trans interior_subset
    have hU := subK.trans (sub i)
    have hc : HasCompactSupport (ρ i) := (hk i).of_isClosed_subset (isClosed_tsupport _) subK
    exact sheet_glue hp (op i) hU fun c =>
      sheet_refine hp c (ρ i).contMDiff hc hU (ρ.nonneg i) (ρ.le_one i)
        (hloc _ (op i) c (fin i c))
  choose A hA using pieces
  exact patch hp (subset_univ _) ρ A hA

end NonlinearBKNMorphism.Subfibrations.Ramification
