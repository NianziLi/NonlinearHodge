import NonlinearBKNMorphism.Geometry.KahlerFibrations.FrameBundleTopology

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X Y G : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] {ρ : G →* (Y ≃ₜ Y)} {f : X → S}

/-- Regularity of product charts. The group is represented by its
action, and families of automorphisms are tested by joint evaluation. -/
def RegularFrames (𝕜 B T V : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [ChartedSpace B S]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T] [ChartedSpace T X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [ChartedSpace V Y]
    (A : FrameAtlas ρ f) : Prop :=
  ContMDiff 𝓘(𝕜,T) 𝓘(𝕜,B) ∞ f ∧
  (∀ i s, s ∈ A.U i → ∀ y,
    ContMDiffAt ((𝓘(𝕜,B)).prod (𝓘(𝕜,V))) 𝓘(𝕜,T) ∞
      (fun z : S × Y => A.j i z.1 z.2) (s,y)) ∧
  ∀ i x, f x ∈ A.U i → ContMDiffAt 𝓘(𝕜,T) 𝓘(𝕜,V) ∞ (A.r i) x

def RegularCocycle (𝕜 B V : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [ChartedSpace B S]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [ChartedSpace V Y]
    (A : FrameAtlas ρ f) (g : S → S → S → G) : Prop :=
  (∀ i j, ∀ s ∈ A.U i ∩ A.U j, ∀ y, A.j i s (ρ (g i j s) y) = A.j j s y) ∧
  (∀ i, ∀ s ∈ A.U i, g i i s = 1) ∧
  (∀ i j k, ∀ s ∈ A.U i ∩ A.U j ∩ A.U k, g i j s * g j k s = g i k s) ∧
  ∀ i j, ∀ s ∈ A.U i ∩ A.U j, ∀ y,
    ContMDiffAt ((𝓘(𝕜,B)).prod (𝓘(𝕜,V))) 𝓘(𝕜,V) ∞
      (fun p : S × Y => ρ (g i j p.1) p.2) (s,y)

variable {𝕜 B T V : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [ChartedSpace B S]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T] [ChartedSpace T X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [ChartedSpace V Y]

theorem regular_cocycle {A : FrameAtlas ρ f} (h : RegularFrames 𝕜 B T V A) :
    ∃ g, RegularCocycle 𝕜 B V A g := by
  classical
  let g := fun i j s => if hs : s ∈ A.U i ∩ A.U j then (A.ht i j s hs).choose else 1
  have hg (i j s) (hs : s ∈ A.U i ∩ A.U j) (y : Y) :
      A.j i s (ρ (g i j s) y) = A.j j s y := by
    unfold g
    rw [dite_eq_left hs]
    exact (A.ht i j s hs).choose_spec y
  have hinj (i s) (hs : s ∈ A.U i) : Function.Injective (A.j i s) :=
    Function.LeftInverse.injective (A.hl i s hs)
  refine ⟨g,hg,?_,?_,?_⟩
  · intro i s hs
    apply A.hρ
    apply Homeomorph.ext
    intro y
    rw [map_one]
    exact hinj i s hs (hg i i s ⟨hs,hs⟩ y)
  · intro i j k s hs
    apply A.hρ
    apply Homeomorph.ext
    intro y
    rw [map_mul]
    apply hinj i s hs.1.1
    change A.j i s (ρ (g i j s) (ρ (g j k s) y)) = _
    rw [hg i j _ hs.1,hg j k _ ⟨hs.1.2,hs.2⟩,hg i k _ ⟨hs.1.1,hs.2⟩]
  · intro i j s hs y
    have ht : f (A.j j s y) ∈ A.U i := by rw [A.hov j s hs.2]; exact hs.1
    have hu := (h.2.2 i _ ht).comp (s,y) (h.2.1 j s hs.2 y)
    apply hu.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((A.hU i |>.inter (A.hU j)).mem_nhds hs)] with p hp
    have h' : p.1 ∈ A.U i ∩ A.U j := hp
    change ρ (g i j p.1) p.2 = A.r i (A.j j p.1 p.2)
    rw [← hg i j _ h' p.2,A.hl i p.1 h'.1]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
