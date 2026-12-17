import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTransition

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}



variable {s t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (L : ComplexLieChart e)

theorem surfaceChange_continuous :
    Continuous (fun z : ↥(N.domain ∩ M.domain) × CurveFiber f t =>
      surfaceChange N M z.1 z.2) := by
  let V := ↥(N.domain ∩ M.domain) × CurveFiber f t
  let j : V → ↥M.domain × CurveFiber f t :=
    fun z => (⟨z.1.val,z.1.property.2⟩,(M.marking.fiber ⟨t,M.mem⟩).symm z.2)
  have hj : Continuous j :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((M.marking.fiber ⟨t,M.mem⟩).symm.continuous.comp continuous_snd)
  let a : V → {x : X // f x ∈ N.domain} :=
    fun z => ⟨(M.marking.chart (j z)).val,
      by rw [M.marking.over]; exact z.1.property.1⟩
  have ha : Continuous a := (M.marking.forward.comp hj).subtype_mk _
  exact (N.marking.fiber ⟨s,N.mem⟩).continuous.comp (N.marking.inverse.comp ha)

private theorem evaluation_homotopy {U V W : Type*} [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace W] {a b : U}
    (e : U → V ≃ₜ W) (h : Continuous (fun z : U × V => e z.1 z.2))
    (p : Path a b) :
    (⟨e a,(e a).continuous⟩ : C(V,W)).Homotopic ⟨e b,(e b).continuous⟩ := by
  let f : unitInterval × V → U × V := fun z => (p z.1,z.2)
  have hf : Continuous f := (p.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨⟨⟨(fun z : U × V => e z.1 z.2) ∘ f,h.comp hf⟩,?_,?_⟩⟩
  · intro y
    change e (p 0) y = e a y
    rw [p.source]
  · intro y
    change e (p 1) y = e b y
    rw [p.target]

theorem overlap_homotopy (a b : ↥(N.domain ∩ M.domain)) (p : Path a b) :
    (⟨surfaceChange N M a,(surfaceChange N M a).continuous⟩ :
      C(CurveFiber f t,CurveFiber f s)).Homotopic
        ⟨surfaceChange N M b,(surfaceChange N M b).continuous⟩ := by
  exact evaluation_homotopy (surfaceChange N M) (surfaceChange_continuous N M) p

theorem fiberChange_constant
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (a b : ↥(N.domain ∩ M.domain)) (p : Path a b) :
    fiberChange N M L b = fiberChange N M L a := by
  let := curveCharts A genus t
  let : LocallyPathConnectedSpace (CurveFiber f t) := ChartedSpace.locallyPathConnectedSpace ℂ _
  obtain ⟨H⟩ := overlap_homotopy N M a b p
  apply Equiv.ext
  intro y
  apply flatValue_injective
  rw [fiberChange_class,fiberChange_class,GermContinuation.homotopic_pull H]

/-- In a neighborhood of each point of the overlap the two de Rham
products differ by a single biholomorphism of character coordinates. -/
theorem fiberChange_locally_constant
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (a : ↥(N.domain ∩ M.domain)) :
    ∀ᶠ b in 𝓝 a, fiberChange N M L b = fiberChange N M L a := by
  let e := (A.localChart s).e
  let U := N.domain ∩ M.domain
  have h : (e.restr U).source = U := by
    rw [e.restr_source' U (N.isOpen.inter M.isOpen)]
    exact inter_eq_right.mpr (fun _ h => N.source h.1)
  have hp : LocallyPathConnectedSpace ↥(e.restr U).source :=
    (e.restr U).isOpenEmbedding_restrict.locallyPathConnectedSpace
  rw [h] at hp
  let : LocallyPathConnectedSpace ↥(N.domain ∩ M.domain) := hp
  filter_upwards [(IsOpen.pathComponent a).mem_nhds (Joined.refl a)] with b hb
  obtain ⟨p⟩ := show Joined a b from hb
  exact fiberChange_constant N M L genus a b p

/-- The locally fixed coordinate change acts on the second component
of the actual de Rham products and leaves the base argument untouched. -/
theorem overlap_change
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (a : ↥(N.domain ∩ M.domain)) :
    ∀ᶠ b in 𝓝 a, ∀ x : FiberSpace L (curveCoordinates A) b.val,
      fiberCoordinate M L ⟨b.val,b.property.2⟩ x =
        fiberChange N M L a (fiberCoordinate N L ⟨b.val,b.property.1⟩ x) := by
  filter_upwards [fiberChange_locally_constant N M L genus a] with b hb
  intro x
  rw [← hb]
  exact congrArg (fiberCoordinate M L ⟨b.val,b.property.2⟩)
    ((fiberCoordinate N L ⟨b.val,b.property.1⟩).symm_apply_apply x).symm

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
