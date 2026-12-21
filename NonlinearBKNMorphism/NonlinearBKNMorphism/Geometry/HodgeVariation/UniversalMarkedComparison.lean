import NonlinearBKNMorphism.Geometry.HodgeVariation.HolomorphicMarkedPullback
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T] [IsManifold 𝓘(ℝ,W) ∞ B]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}

variable {K L ι : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace K Y] [ChartedSpace L Z]
  {F : ι → Patch.{u,v} V o} [∀ i, ChartedSpace L (F i).X]

variable [TopologicalSpace ↥(smoothClasses.{u,v} o)] [ChartedSpace V ↥(smoothClasses.{u,v} o)]
  [TopologicalSpace (TotalSpace.{u,v} o)] [ChartedSpace L (TotalSpace.{u,v} o)]
  [CompactSpace S] [T2Space S] {g : ℕ}

theorem classify_by_centers (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hF : ∀ i a, LocalModel L (chartPoint (F i) a))
    (hB : ∀ i a, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (parameter (F i) a))
    (hx : ∀ z, ComplexAtlas (Fiber p z)) (h : LocalInduction W K L m F)
    (hp : ContMDiff 𝓘(ℂ,K) 𝓘(ℂ,W) 1 p) :
    ∃! φ : B → ↥(smoothClasses.{u,v} o),
      ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ ∧
      ∃! e, MarkedIso W K L hx m φ e := by
  obtain ⟨e,he⟩ := existence_iso hx h hg h2 hp hF
  let φ := value hx h.baseInduced
  have hφ : ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ := value_holomorphic hx h.baseInduced hB
  obtain ⟨ψ,hψ,hψ'⟩ := classify_holomorphically hx h.baseInduced hg h2 hB
  have uniqueMatch (k : B → ↥(smoothClasses.{u,v} o))
      (f : Y ≃ₜ Pullback (base o) k) (hf : MarkedIso W K L hx m k f) :
      ∃! u, Matches o hx m (Subtype.val ∘ k) u :=
    ⟨_,hf.1,fun _ h' => (classifyOnSets o hx m hg h2).2 _ _ _ h' hf.1⟩
  refine ⟨φ,⟨hφ,e,he,?_⟩,?_⟩
  · intro k hk
    have heq := (uniqueMatch φ e he).unique hk.1 he.1
    apply Homeomorph.ext
    intro y
    exact (unrestricted φ).injective (Equiv.congr_fun heq y)
  · rintro k ⟨hk,f,hf,_⟩
    exact (hψ' k ⟨hk,uniqueMatch k f hf⟩).trans (hψ' φ ⟨hφ,uniqueMatch φ e he⟩).symm

theorem projection_holomorphic (hc : Centers F)
    (hp : ∀ i, ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (F i).p)
    (hF : ∀ i a, LocalModel L (chartPoint (F i) a))
    (hB : ∀ i a, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (parameter (F i) a)) :
    ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,v} o) := by
  intro w
  obtain ⟨⟨i,a⟩,z,rfl⟩ := chartPoint_cover F hc w
  obtain ⟨r,_,hr⟩ := (hF i a).2 z
  apply (((hB i a).comp (hp i) _).comp _ hr.self_of_nhds.1).congr_of_eventuallyEq
  filter_upwards [hr] with x hx
  exact congrArg (base o) hx.2.symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
