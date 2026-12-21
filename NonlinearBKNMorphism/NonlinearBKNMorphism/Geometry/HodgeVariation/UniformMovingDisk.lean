import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffSmoothMarkedClasses
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter Topology Set TopologicalSpace
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

/-- A fixed positive radius works at every point of the reference surface.
The coordinate family and its bound may depend on the center, but work
on the full closed ball for parameters in a neighborhood of the given one. -/
theorem uniformMovingDisk {S : Type v} [MetricSpace S] [CompactSpace S]
    {A : Type*} [TopologicalSpace A] {C : A → Curve.{u,v} S}
    (h : MovingCharts C) (a : A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : S,
      ∃ (e : ∀ b, OpenPartialHomeomorph (C b).X ℂ) (M : ℝ), 0 < M ∧
        ∀ᶠ b in 𝓝 a, ∀ t ∈ Metric.closedBall s δ,
          Adapted (e b) ((C b).mark t) ∧ ContinuousAt (coordinate C e) (b,t) ∧
            ‖coordinate C e (b,t)‖ ≤ M := by
  have localCover (s : S) : ∃ V : Set S, IsOpen V ∧ s ∈ V ∧
      ∃ (e : ∀ b, OpenPartialHomeomorph (C b).X ℂ) (M : ℝ), 0 < M ∧
        ∀ᶠ b in 𝓝 a, ∀ t ∈ V,
          Adapted (e b) ((C b).mark t) ∧ ContinuousAt (coordinate C e) (b,t) ∧
            ‖coordinate C e (b,t)‖ ≤ M := by
    obtain ⟨e,he,_⟩ := h a s
    let M := ‖coordinate C e (a,s)‖ + 1
    have hm : ‖coordinate C e (a,s)‖ < M := lt_add_one _
    have hb : ∀ᶠ z : A × S in 𝓝 (a,s), ‖coordinate C e z‖ < M :=
      he.self_of_nhds.2.norm.eventually (gt_mem_nhds hm)
    obtain ⟨U,V,ho,ha,hv,hs,sub⟩ := mem_nhds_prod_iff'.mp (he.and hb)
    refine ⟨V,hv,hs,e,M,(norm_nonneg _).trans_lt hm,?_⟩
    filter_upwards [ho.mem_nhds ha] with b hbu
    intro t ht
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := sub (show (b,t) ∈ U ×ˢ V from ⟨hbu,ht⟩)
    exact ⟨h₁,h₂,h₃.le⟩
  choose V ho hs H using localCover
  have cover : (univ : Set S) ⊆ ⋃ s, V s := fun s _ => mem_iUnion.mpr ⟨s,hs s⟩
  obtain ⟨r,hr,hr'⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho cover
  refine ⟨r/2,half_pos hr,?_⟩
  intro s
  obtain ⟨i,hi⟩ := hr' s (mem_univ s)
  obtain ⟨e,M,hm,hb⟩ := H i
  refine ⟨e,M,hm,?_⟩
  filter_upwards [hb] with b hbb
  exact fun t ht => hbb t (hi (Metric.closedBall_subset_ball (half_lt_self hr) ht))

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
