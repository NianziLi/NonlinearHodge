import NonlinearBKNMorphism.Geometry.Correspondence.CompactActionLift
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Smooth orbit families for σ-compact Lie groups

A continuous injection from a σ-compact space to a Hausdorff space is
an embedding on each compact set. Baire's theorem finds a nonempty open
region on which a given lift stays in just one such set. For the product
of all orbit maps this gives the continuity needed to apply a local
inverse in finitely many orbit charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Filter Set
open scoped Manifold Topology ContDiff

/-- A continuous injection recovers continuity on a nonempty open
part of the original domain. -/
theorem exists_open_continuousOn_of_comp
    {S H T : Type*} [TopologicalSpace S] [BaireSpace S]
    [TopologicalSpace H] [SigmaCompactSpace H] [TopologicalSpace T] [T2Space T]
    {F : H → T} (hc : Continuous F) (hi : Function.Injective F)
    {g : S → H} {U : Set S} (ho : IsOpen U) (hn : U.Nonempty)
    (hg : ContinuousOn (F ∘ g) U) :
    ∃ W : Set S, W ⊆ U ∧ IsOpen W ∧ W.Nonempty ∧ ContinuousOn g W := by
  let : BaireSpace U := ho.baireSpace
  let : Nonempty U := hn.to_subtype
  let f : U → T := U.domRestrict (F ∘ g)
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp hg
  let Z (n : ℕ) := f ⁻¹' (F '' compactCovering H n)
  have hz (n : ℕ) : IsClosed (Z n) :=
    ((isCompact_compactCovering H n).image hc).isClosed.preimage hf
  have hall : ⋃ n, Z n = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (g x.val)
    exact ⟨n,g x.val,hn,rfl⟩
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed hz hall
  let W := Subtype.val '' interior (Z n)
  have hw : W ⊆ U := by
    rintro _ ⟨t,_,rfl⟩
    exact t.property
  refine ⟨W,hw,ho.isOpenMap_subtype_val _ isOpen_interior,hn.image _,?_⟩
  let K := compactCovering H n
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_compactCovering H n)
  let φ : K → T := F ∘ Subtype.val
  have hφ : Topology.IsEmbedding φ :=
    ((hc.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding
  have hk : MapsTo g W K := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨y,hy,he⟩ := interior_subset ht
    exact hi (show F y = F (g t.val) from he) ▸ hy
  let k : W → K := fun t => ⟨g t.val,hk t.property⟩
  have hk' : Continuous k := hφ.isInducing.continuous_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp (hg.mono hw))
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hk')

variable {H E Y V : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E H]
    [LieGroup 𝓘(ℝ,E) ∞ H]
    [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,V) ∞ Y]
    [MulAction H Y] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ H Y]

local notation "IH" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,V)


variable {S B : Type*} [TopologicalSpace S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace B S] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {k : S → H} {s : S}

local notation "IS" => 𝓘(ℝ,B)

/-- Once the parameter is continuous, no compactness is needed to recover
smoothness by sampling finitely many orbits. -/
theorem contMDiffAt_of_continuousAt_inverse_orbits
    (faithful : ∀ h l : H, (∀ y : Y, h • y = l • y) → h = l)
    (hk : ContinuousAt k s) (h : ∀ y : Y, ContMDiffAt IS IY ∞ (fun t => (k t)⁻¹ • y) s) :
    ContMDiffAt IS IH ∞ k s := by
  obtain ⟨t,g,hg,he⟩ := orbit_local_inverse_at (E := E) (V := V) faithful (k s)
  let u (r : S) (i : t) := chartAt V i.val ((k r)⁻¹ • (k s • i.val))
  have hu : ContMDiffAt IS 𝓘(ℝ,t → V) ∞ u s := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have hc : ContMDiffAt IY IY ∞ (chartAt V i.val) ((k s)⁻¹ • (k s • i.val)) := by
      rw [inv_smul_smul]
      exact (contMDiffOn_chart (I := IY) (n := ∞) (x := i.val)).contMDiffAt
        ((chartAt V i.val).open_source.mem_nhds (mem_chart_source _ _))
    exact hc.comp s (h (k s • i.val))
  have hd : ContMDiffAt 𝓘(ℝ,t → V) IH ∞ g (u s) := by simpa only [u,inv_smul_smul] using hg
  apply (hd.comp s hu).congr_of_eventuallyEq
  exact (hk.eventually he).mono fun _ hx => hx.symm

variable [SigmaCompactSpace H] [T2Space Y] [BaireSpace S] {U : Set S}

/-- Every nonempty open subset contains a nonempty open region where the
parameter is smooth. The domain may be any Baire manifold. -/
theorem exists_open_contMDiffAt_of_inverse_orbits
    (faithful : ∀ h l : H, (∀ y : Y, h • y = l • y) → h = l)
    (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ t ∈ U, ∀ y : Y, ContMDiffAt IS IY ∞ (fun u => (k u)⁻¹ • y) t) :
    ∃ W : Set S, W ⊆ U ∧ IsOpen W ∧ W.Nonempty ∧ ∀ t ∈ W, ContMDiffAt IS IH ∞ k t := by
  let F := fun (a : H) (y : Y) => a⁻¹ • y
  have hc : Continuous F := continuous_pi fun y =>
    (smooth_inverse_orbit (K := H) (L := E) (E := V) y).continuous
  have hi : Function.Injective F :=
    fun a b hab => inv_injective (faithful _ _ (congrFun hab))
  have hg : ContinuousOn (F ∘ k) U := fun t ht =>
    (continuousAt_pi.mpr (fun y => (h t ht y).continuousAt)).continuousWithinAt
  obtain ⟨W,hw,hwo,hwn,hk⟩ := exists_open_continuousOn_of_comp hc hi ho hn hg
  refine ⟨W,hw,hwo,hwn,fun t ht => ?_⟩
  exact contMDiffAt_of_continuousAt_inverse_orbits faithful
    (hk.continuousAt (hwo.mem_nhds ht)) (h t (hw ht))

theorem exists_contMDiffAt_of_inverse_orbits
    (faithful : ∀ h l : H, (∀ y : Y, h • y = l • y) → h = l)
    (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ t ∈ U, ∀ y : Y, ContMDiffAt IS IY ∞ (fun u => (k u)⁻¹ • y) t) :
    ∃ t ∈ U, ContMDiffAt IS IH ∞ k t := by
  obtain ⟨W,hw,_,⟨t,ht⟩,hk⟩ :=
    exists_open_contMDiffAt_of_inverse_orbits (E := E) faithful ho hn h
  exact ⟨t,hw ht,hk t ht⟩

end NonlinearBKNMorphism.Coupling.Associated
