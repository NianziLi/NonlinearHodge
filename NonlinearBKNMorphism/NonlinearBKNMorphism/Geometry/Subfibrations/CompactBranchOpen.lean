import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchDegree

/-!
# Remark 5.2(i): the compact ramified covering

Finite fibers separate in the Hausdorff source. Regular points are
dense; around each base point the regular values form a connected
dense set in arbitrarily small chart balls. These two facts imply
openness even at a branch point and a bound on every fiber by the
common number of sheets over the regular values.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.CompactBranch

open Set Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

variable {D B T S : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    {p : T → S} (hp : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

local notation "I₁" => 𝓘(ℂ,D)
local notation "I₂" => 𝓘(ℂ,B)

variable (hd : ∀ s : S, IsDiscrete (p ⁻¹' {s}))
    (dim : Module.finrank ℂ D = Module.finrank ℂ B)

include hp hd dim in
theorem regular_points_dense : Dense (ramification D B p)ᶜ := by
  let e := ContinuousLinearEquiv.ofFinrankEq dim.symm
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  let a := chartAt D x
  let c := chartAt B (p x)
  let V := domain D B p x (p x) ∩ a.symm ⁻¹' U
  have hv : IsOpen V := by
    have h := a.symm.isOpen_inter_preimage ho
    rw [show V = domain D B p x (p x) ∩ (a.target ∩ a.symm ⁻¹' U) from
      Set.Subset.antisymm (fun _ t => ⟨t.1,t.1.1,t.2⟩) (fun _ t => ⟨t.1,t.2.2⟩)]
    exact (domain_open hp x (p x)).inter h
  have ha : x ∈ a.source := mem_chart_source _ _
  have hz : a x ∈ V := by
    refine ⟨⟨a.map_source ha,?_⟩,?_⟩
    · change p (a.symm (a x)) ∈ c.source
      rw [a.left_inv ha]
      exact mem_chart_source _ _
    · change a.symm (a x) ∈ U
      rwa [a.left_inv ha]
  obtain ⟨y,hy,hn⟩ := regular_somewhere (f := e ∘ expression D B p x (p x)) hv ⟨_,hz⟩
    (fun z h => (e.toContinuousLinearMap.analyticAt _).comp (expression_analytic hp x (p x) z h.1))
    (fun z h => isolated hp hd e x (p x) z h.1)
  exact ⟨a.symm y,hy.2,mt (jac_zero hp e x (p x) hy.1).mpr hn⟩

include hp in
private theorem open_at_regular {x : T} (hx : x ∉ ramification D B p)
    {U : Set T} (hu : U ∈ 𝓝 x) : p x ∈ interior (p '' U) := by
  obtain ⟨e,he,hh⟩ := regular_diffeomorph hp x hx
  apply mem_interior_iff_mem_nhds.mpr
  rw [hh he]
  refine mem_of_superset (e.toOpenPartialHomeomorph.image_mem_nhds he
    (inter_mem (e.open_source.mem_nhds he) hu)) ?_
  rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
  exact ⟨y,hy',hh hy⟩

variable [CompactSpace T] [T2Space T] [T2Space S]

include hp hd dim in
theorem open_map : IsOpenMap p := by
  let _ : SecondCountableTopology T := ChartedSpace.secondCountable_of_sigmaCompact D T
  intro U ho
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨V,hV,hV'⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (hd (p x)) x
    (show x ∈ p ⁻¹' {p x} from rfl)
  have h₀ : x ∈ V := (show x ∈ V ∩ (p ⁻¹' {p x}) by rw [hV']; rfl).1
  obtain ⟨K,hK,hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (ho.mem_nhds hx) (hV.mem_nhds h₀))
  have hbd : IsClosed (p '' (K \ interior K)) :=
    hp.continuous.isClosedMap _ (hclosed.sdiff isOpen_interior)
  have hne : p x ∉ p '' (K \ interior K) := by
    rintro ⟨z,⟨hz,hz'⟩,he⟩
    have he' : z = x := show z ∈ ({x} : Set T) by
      rw [← hV']; exact ⟨(hsub hz).2,he⟩
    exact hz' (he'.symm ▸ mem_interior_iff_mem_nhds.mpr hK)
  obtain ⟨W,hw,hxW,hW,conn⟩ := regular_neighborhood hp hd dim (p x)
    (hbd.isOpen_compl.mem_nhds hne)
  have hc : IsClosed (p '' K) := hp.continuous.isClosedMap _ hclosed
  have hr := regular_values_dense hp dim
  have hinc : W ∩ (branch D B p)ᶜ ⊆ interior (p '' K) ∪ (p '' K)ᶜ := by
    intro y hy
    by_cases hm : y ∈ p '' K
    · obtain ⟨z,hz,rfl⟩ := hm
      have hi : z ∈ interior K := by
        by_contra h
        exact hW hy.1 ⟨z,⟨hz,h⟩,rfl⟩
      exact Or.inl (open_at_regular hp (fun h => hy.2 ⟨z,h,rfl⟩) (mem_interior_iff_mem_nhds.mp hi))
    exact Or.inr hm
  have hi : (W ∩ (branch D B p)ᶜ ∩ interior (p '' K)).Nonempty := by
    obtain ⟨z,⟨hz,hz'⟩,hn⟩ := dense_iff_inter_open.mp (regular_points_dense hp hd dim)
      (interior K ∩ p ⁻¹' W) (isOpen_interior.inter (hw.preimage hp.continuous))
      ⟨x,mem_interior_iff_mem_nhds.mpr hK,hxW⟩
    have hpz := open_at_regular hp (x := z) hn (mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨y,⟨hy,hy'⟩,hy''⟩ := dense_iff_inter_open.mp hr (W ∩ interior (p '' K))
      (hw.inter isOpen_interior) ⟨p z,hz',hpz⟩
    exact ⟨y,⟨hy,hy''⟩,hy'⟩
  have h₁ := conn.subset_left_of_subset_union isOpen_interior hc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hinc hi
  exact mem_of_superset (hw.mem_nhds hxW) ((hr.open_subset_closure_inter hw).trans
    ((closure_minimal (h₁.trans interior_subset) hc).trans
      (image_mono (hsub.trans inter_subset_left))))

include hp hd dim in
theorem cardinal_bound {d : ℕ}
    (h : ∀ s ∉ branch D B p, (p ⁻¹' {s}).ncard = d) (s : S) :
    (p ⁻¹' {s}).ncard ≤ d := by
  let _ : SecondCountableTopology T := ChartedSpace.secondCountable_of_sigmaCompact D T
  obtain ⟨_,U,hs,ho,_,h₀⟩ := Subexamples.MultiSection.sheets_nearby (open_map hp hd dim)
    (finite_fibers hp hd) s
  obtain ⟨t,ht,hreg⟩ := dense_iff_inter_open.mp (regular_values_dense hp dim)
    _ ho ⟨s,hs⟩
  rw [← h t hreg]
  exact (h₀ t ht).1

include hp hd dim in
/-- Remark 5.2(i). The finite degree is positive and constant away
from the branch values and bounds the number of distinct points over
any value. Both complements are dense, including on disconnected sources. -/
theorem finite_ramified_covering [ConnectedSpace S] (onto : Function.Surjective p) :
    IsOpenMap p ∧ IsProperMap p ∧ (∀ s, (p ⁻¹' {s}).Finite) ∧ LocallySemiFinite p ∧
    LocallyPrincipal D (ramification D B p) ∧ IsClosed (ramification D B p) ∧
    ramification D B p ≠ univ ∧ Dense (ramification D B p)ᶜ ∧
    IsOpen (branch D B p)ᶜ ∧ IsConnected (branch D B p)ᶜ ∧ Dense (branch D B p)ᶜ ∧
    Dense (p ⁻¹' (branch D B p)ᶜ) ∧
    IsLocalDiffeomorphOn I₁ I₂ ∞ p (p ⁻¹' (branch D B p)ᶜ) ∧
    IsCoveringMapOn p (branch D B p)ᶜ ∧
    IsCoveringMap ((branch D B p)ᶜ.restrictPreimage p) ∧
    ∃ d : ℕ, 0 < d ∧ (∀ s ∉ branch D B p, (p ⁻¹' {s}).ncard = d) ∧
      ∀ s, (p ⁻¹' {s}).ncard ≤ d := by
  let _ : SecondCountableTopology T := ChartedSpace.secondCountable_of_sigmaCompact D T
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := compact_branch hp dim onto hd
  have ho := open_map hp hd dim
  obtain ⟨d,hpos,hd'⟩ := finite_degree hp hd dim onto
  exact ⟨ho,h₁,h₂,h₃,h₄,h₅,h₆,regular_points_dense hp hd dim,h₇,regular_connected hp hd dim,
    h₈,h₈.preimage ho,h₉,h₁₀,h₁₁,d,hpos,hd',cardinal_bound hp hd dim hd'⟩

end NonlinearBKNMorphism.Subfibrations.CompactBranch
