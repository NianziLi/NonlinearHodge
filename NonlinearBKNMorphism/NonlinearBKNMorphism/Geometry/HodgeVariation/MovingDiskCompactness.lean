import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffSmoothMarkedClasses

open Filter Topology Set

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation

section Limits

variable {R S : Type*} [TopologicalSpace R] [TopologicalSpace S]

/-- Continuous convergence from a subset gives convergence at every fixed argument. -/
private theorem convergence_fixed {E : Set R} {v : R → S → S}
    (h : ∀ z ∈ closure E, ∀ s : S, Tendsto (fun w : R × S => v w.1 w.2)
      ((𝓝[E] z) ×ˢ 𝓝 s) (𝓝 (v z s))) (z : R) (hz : z ∈ closure E) (s : S) :
    Tendsto (fun w => v w s) (𝓝[E] z) (𝓝 (v z s)) :=
  (h z hz s).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- First shrink the output neighborhood to a closed neighborhood.
A product estimate on E then holds on the closure by keeping the
surface point fixed and passing to the limit in the parameter. -/
private theorem evaluation_closure [RegularSpace S] {E : Set R} {v : R → S → S}
    (h : ∀ z ∈ closure E, ∀ s : S, Tendsto (fun w : R × S => v w.1 w.2)
      ((𝓝[E] z) ×ˢ 𝓝 s) (𝓝 (v z s))) :
    Continuous (fun w : ↥(closure E) × S => v w.1.val w.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨z,s⟩ U hU
  obtain ⟨V,hV,hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨Z,hZ,T,hT,hprod⟩ := Filter.mem_prod_iff.mp (h z.val z.property s hV)
  obtain ⟨W,hW,hinter⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hZ
  obtain ⟨O,hO,ho,hz⟩ := mem_nhds_iff.mp hW
  rw [nhds_prod_eq]
  refine Filter.mem_prod_iff.mpr ⟨Subtype.val ⁻¹' O,
    continuous_subtype_val.continuousAt (ho.mem_nhds hz),T,hT,?_⟩
  rintro ⟨w,t⟩ ⟨hw,ht⟩
  change v w.val t ∈ U
  let : NeBot (𝓝[E] w.val) := mem_closure_iff_nhdsWithin_neBot.mp w.property
  apply hsub
  apply hclosed.mem_of_tendsto (convergence_fixed h w.val w.property t)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show w.val ∈ O from hw)),
    self_mem_nhdsWithin] with r hr hre
  exact hprod (show (r,t) ∈ Z ×ˢ T from ⟨hinter ⟨hO hr,hre⟩,ht⟩)

/-- A varying inverse can be evaluated in the moving forward map. -/
private theorem inverse_closure [T2Space S] {E : Set R} {v u : R → S → S}
    (h : ∀ z ∈ closure E, ∀ s : S, Tendsto (fun w : R × S => v w.1 w.2)
      ((𝓝[E] z) ×ˢ 𝓝 s) (𝓝 (v z s)))
    (k : ∀ z ∈ closure E, ∀ s : S, Tendsto (fun w : R × S => u w.1 w.2)
      ((𝓝[E] z) ×ˢ 𝓝 s) (𝓝 (u z s)))
    (hi : ∀ z ∈ E, Function.LeftInverse (v z) (u z))
    (z : R) (hz : z ∈ closure E) : Function.LeftInverse (v z) (u z) := by
  intro s
  let : NeBot (𝓝[E] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hl : Tendsto (fun w => v w (u w s)) (𝓝[E] z) (𝓝 (v z (u z s))) :=
    (h z hz (u z s)).comp (tendsto_id.prodMk (convergence_fixed k z hz s))
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hi w hw s).symm

end Limits

/-- Keep both directions in the pointwise product. If evaluations
converge continuously from E at every closure point, both evaluations
on the closure are jointly continuous and every pair remains inverse. -/
theorem comparison_envelope {S A B : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [TopologicalSpace A] [TopologicalSpace B]
    (E : Set (ComparisonSpace A B S))
    (h : ∀ z ∈ closure E, ∀ s : S,
      Tendsto (fun w : ComparisonSpace A B S × S => w.1.2.1 w.2)
        ((𝓝[E] z) ×ˢ 𝓝 s) (𝓝 (z.2.1 s)))
    (k : ∀ z ∈ closure E, ∀ s : S,
      Tendsto (fun w : ComparisonSpace A B S × S => w.1.2.2 w.2)
        ((𝓝[E] z) ×ˢ 𝓝 s) (𝓝 (z.2.2 s)))
    (hinv : ∀ z ∈ E, Function.LeftInverse z.2.1 z.2.2 ∧ Function.LeftInverse z.2.2 z.2.1) :
    Continuous (fun w : ↥(closure E) × S => w.1.val.2.1 w.2) ∧
    Continuous (fun w : ↥(closure E) × S => w.1.val.2.2 w.2) ∧
    ∀ z ∈ closure E, Function.LeftInverse z.2.1 z.2.2 ∧ Function.LeftInverse z.2.2 z.2.1 := by
  refine ⟨evaluation_closure (v := fun z : ComparisonSpace A B S => z.2.1) h,
    evaluation_closure (v := fun z : ComparisonSpace A B S => z.2.2) k,?_⟩
  intro z hz
  exact ⟨inverse_closure (v := fun x : ComparisonSpace A B S => x.2.1)
      (u := fun x => x.2.2) h k (fun x hx => (hinv x hx).1) z hz,
    inverse_closure (v := fun x : ComparisonSpace A B S => x.2.2)
      (u := fun x => x.2.1) k h (fun x hx => (hinv x hx).2) z hz⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
