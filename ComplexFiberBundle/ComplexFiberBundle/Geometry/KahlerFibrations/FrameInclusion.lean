import ComplexFiberBundle.Geometry.KahlerFibrations.FrameAssociatedQuotient

noncomputable section
open Set Topology

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.FrameAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X Y G : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace Y] [Group G] {ρ : G →* (Y ≃ₜ Y)} {f : X → S} (A : FrameAtlas ρ f)

variable {K : Type*} [Group K] {σ : K →* (Y ≃ₜ Y)} (B : FrameAtlas σ f)

variable [LocallyCompactSpace Y]

/-- Both quotients are evaluated in the same total space. -/
def associatedChange : B.Associated ≃ₜ A.Associated :=
  B.evalHomeo.trans A.evalHomeo.symm

theorem associatedChange_eval (w : B.Associated) :
    A.evalHomeo (A.associatedChange B w) = B.evalHomeo w :=
  A.evalHomeo.apply_symm_apply _

theorem associatedChange_over (w : B.Associated) :
    A.associatedProj (A.associatedChange B w) = B.associatedProj w := by
  rw [← A.evalHomeo_over,A.associatedChange_eval, B.evalHomeo_over]

theorem associatedChange_class (p : B.Frame) (q : A.Frame)
    (he : ∀ y, A.ev (q,y) = B.ev (p,y)) (y : Y) :
    A.associatedChange B (B.classOf (p,y)) = A.classOf (q,y) := by
  apply A.evalHomeo.injective
  rw [A.associatedChange_eval,B.evalHomeo_apply,A.evalHomeo_apply,he]

/-- A reduction whose local frames are full frames embeds into the
full frame space with the subspace topology. The embedding is over the
base and equivariant, and both quotient evaluations agree on every
representative. -/
theorem frame_inclusion (ι : K →* G) (hι : ∀ k, ρ (ι k) = σ k)
    (h : ∀ i, ∀ s ∈ B.U i, ∃ j, s ∈ A.U j ∧
      ∃ g : G, ∀ y : Y, B.j i s y = A.j j s (ρ g y)) :
    ∃ e : B.Frame → A.Frame, IsEmbedding e ∧
      (∀ p, A.proj (e p) = B.proj p) ∧
      (∀ p k, e (B.act p k) = A.act (e p) (ι k)) ∧
      (∀ p y, A.ev (e p,y) = B.ev (p,y)) ∧
      ∀ p y, A.evalHomeo (A.classOf (e p,y)) = B.evalHomeo (B.classOf (p,y)) := by
  have mem (p : B.Frame) : ∃ j, p.val.1 ∈ A.U j ∧
      ∃ g : G, ∀ y, p.val.2 y = A.j j p.val.1 (ρ g y) := by
    obtain ⟨i,hi,k,hk⟩ := p.property
    obtain ⟨j,hj,g,hg⟩ := h i p.val.1 hi
    refine ⟨j,hj,g * ι k,fun y => ?_⟩
    rw [hk,hg,map_mul,Homeomorph.mul_apply,hι]
  let e : B.Frame → A.Frame := fun p => ⟨p.val,mem p⟩
  refine ⟨e,?_,fun _ => rfl,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · exact IsEmbedding.of_comp (g := (Subtype.val : A.Frame → S × C(Y,X)))
      (continuous_subtype_val.subtype_mk mem) continuous_subtype_val
      (IsEmbedding.subtypeVal (p := fun p : S × C(Y,X) => ∃ i, p.1 ∈ B.U i ∧
        ∃ k : K, ∀ y, p.2 y = B.j i p.1 (σ k y)))
  · intro p k
    apply A.frame_ext
    · rfl
    intro y
    change (B.act p k).val.2 y = (A.act (e p) (ι k)).val.2 y
    rw [B.act_apply,A.act_apply,hι]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.FrameAtlas
end
