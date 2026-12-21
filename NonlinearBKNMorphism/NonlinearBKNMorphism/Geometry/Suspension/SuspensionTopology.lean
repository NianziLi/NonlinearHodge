import NonlinearBKNMorphism.Geometry.Suspension.SuspensionProjection
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy

/-! # Hausdorffness and second countability of the holomorphic suspension -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] [Nonempty Y]
  (p : E → S) (preserve : ∀ g : Γ, ∀ e : E, p (g • e) = p e)
  (hp : Continuous p) (A : DeckAtlas p preserve)

local notation "T" => Total Γ E Y

include hp A in
theorem DeckAtlas.t2Space [T2Space S] [T2Space Y] : T2Space T := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y h
  let π := project (Y := Y) p preserve
  by_cases eq : π x = π y
  · let s := π x
    let e := trivialization (Y := Y) p preserve (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
    have hx : x ∈ e.source := e.mem_source.mpr (A.mem s)
    have hy : y ∈ e.source := e.mem_source.mpr (show π y ∈ A.domain s from eq ▸ (show π x ∈ A.domain s from A.mem s))
    have ne : e x ≠ e y := fun he => h (e.toOpenPartialHomeomorph.injOn hx hy he)
    exact (e.toOpenPartialHomeomorph.continuousAt hx).disjoint
      (disjoint_nhds_nhds.mpr ne) (e.toOpenPartialHomeomorph.continuousAt hy)
  · have hπ := continuous_project (Y := Y) p preserve hp
    exact (hπ.tendsto x).disjoint (disjoint_nhds_nhds.mpr eq) (hπ.tendsto y)

include hp A in
omit [Nonempty Y] in
theorem DeckAtlas.secondCountable [SecondCountableTopology S] [SecondCountableTopology Y] :
    SecondCountableTopology T := by
  obtain ⟨K, hK, cov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun s => (A.domain s : Set S)) (fun s => (A.domain s).isOpen.mem_nhds (A.mem s))
  letI := hK.to_subtype
  let π := project (Y := Y) p preserve
  let U (i : K) := π ⁻¹' (A.domain i.val : Set S)
  letI (i : K) : SecondCountableTopology (U i) :=
    (productHomeomorph (Y := Y) p preserve (A.chart i.val) hp (A.domain i.val).isOpen).isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
  · exact fun i => (A.domain i.val).isOpen.preimage (continuous_project (Y := Y) p preserve hp)
  · apply Set.eq_univ_of_forall
    intro x
    have h : π x ∈ ⋃ s ∈ K, (A.domain s : Set S) := cov ▸ Set.mem_univ _
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hx⟩

section Bundled

universe u
variable {M N : ComplexManifold.{u}} {E₀ Γ₀ : Type u}
  [Group Γ₀] [TopologicalSpace Γ₀] [DiscreteTopology Γ₀] [TopologicalSpace E₀]
  [MulAction Γ₀ E₀] [MulAction Γ₀ N.carrier] [ContinuousConstSMul Γ₀ N.carrier] [Nonempty N.carrier]
  (q : E₀ → M.carrier) (inv : ∀ g : Γ₀, ∀ e : E₀, q (g • e) = q e)
  (hq : Continuous q) (atlas : DeckAtlas q inv)
  (hol : ∀ g : Γ₀, ContMDiff 𝓘(ℂ,N.model) 𝓘(ℂ,N.model) ⊤ (fun y : N.carrier => g • y))

/-- The diagonal quotient is an object in the category of complex manifolds
used by the monodromy functor. -/
def DeckAtlas.complexManifold : ComplexManifold.{u} where
  carrier := Total Γ₀ E₀ N.carrier
  model := M.model × N.model
  charted := atlas.complexChartedSpace (Y := N.carrier) (B := M.model) (V := N.model) q inv hq
  smoothAtlas := by
    letI : ChartedSpace (M.model × N.model) (Total Γ₀ E₀ N.carrier) := atlas.complexChartedSpace (Y := N.carrier) (B := M.model) (V := N.model) q inv hq
    rw [modelWithCornersSelf_prod]
    exact atlas.isManifold q inv hq hol
  hausdorff := atlas.t2Space q inv hq
  countableBasis := atlas.secondCountable q inv hq

/-- The projection is a morphism in the same complex-manifold category. -/
def DeckAtlas.holomorphicProjection :
    ComplexManifold.HolomorphicMap (atlas.complexManifold (M := M) (N := N) q inv hq hol) M where
  toFun := project q inv
  holomorphic := by
    letI : ChartedSpace (M.model × N.model) (Total Γ₀ E₀ N.carrier) := atlas.complexChartedSpace (Y := N.carrier) (B := M.model) (V := N.model) q inv hq
    change MDifferentiable 𝓘(ℂ,M.model × N.model) 𝓘(ℂ,M.model) (project (Y := N.carrier) q inv)
    rw [modelWithCornersSelf_prod]
    letI : ChartedSpace (ModelProd M.model N.model) (Total Γ₀ E₀ N.carrier) :=
      atlas.complexChartedSpace (Y := N.carrier) q inv hq
    exact (atlas.contMDiff_project (B := M.model) (V := N.model) q inv hq).mdifferentiable (by simp)

end Bundled
end NonlinearHodge.PaperGeometry.Suspension
