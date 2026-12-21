import NonlinearBKNMorphism.Geometry.Coupling.GlobalDescent

/-!
# Product coordinates for an arbitrary smooth base atlas

A smooth trivialization is expressed in the preferred base and fiber
charts. A change of base coordinates gives product charts subordinate
to any prescribed smooth covering atlas. We also restrict to a ball
in the fiber chart when a connected product box is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set
open scoped Manifold ContDiff Topology


open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214
universe u v w z

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver E F Z N Y)

variable [IsManifold 𝓘(ℝ,E) ∞ N]

private theorem product_smooth {U : Set N} {e : OpenPartialHomeomorph Z (N × Y)}
    (tr : SmoothTrivialization (B := E) (V := F) P.f U e)
    (k : OpenPartialHomeomorph N E) (y₀ : Y)
    (reg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k k.source)
    (inv : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k.symm k.target) :
    let q := e.trans (k.prod (chartAt F y₀))
    ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ q q.source ∧
      ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ q.symm q.target := by
  let l := chartAt F y₀
  let q := e.trans (k.prod l)
  constructor
  · intro x hx
    change x ∈ q.source at hx
    have hx' : x ∈ e.source ∧ (e x).1 ∈ k.source ∧ (e x).2 ∈ l.source := hx
    let b := chartAt E (P.f x)
    have hb : (e x).1 ∈ b.source := by
      rw [tr.over_base _ hx'.1]
      exact mem_chart_source _ _
    have hd := tr.forward_smooth (P.f x) y₀
    have hn := (e.continuousAt hx'.1).preimage_mem_nhds
      ((b.open_source.prod l.open_source).mem_nhds (show e x ∈ b.source ×ˢ l.source from
        ⟨hb,hx'.2.2⟩))
    have h₂ := ((ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff _).comp x
      (hd.contMDiffAt (inter_mem (e.open_source.mem_nhds hx'.1) hn))
    have hk : P.f x ∈ k.source := by rw [← tr.over_base _ hx'.1]; exact hx'.2.1
    have h₁ := (reg.contMDiffAt (k.open_source.mem_nhds hk)).comp x (P.smooth x)
    apply ContMDiffAt.contMDiffWithinAt
    apply (h₁.prodMk_space h₂).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx'.1] with z hz
    exact Prod.ext (congrArg k (tr.over_base _ hz)) rfl
  · intro t ht
    change t ∈ q.target at ht
    have ht' : (t.1 ∈ k.target ∧ t.2 ∈ l.target) ∧
        (k.symm t.1,l.symm t.2) ∈ e.target := ht
    let b := chartAt E (k.symm t.1)
    have hb : k.symm t.1 ∈ b.source := mem_chart_source _ _
    have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b b.source := contMDiffOn_chart
    let g (z : E × F) := (b (k.symm z.1),z.2)
    have hg : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ g t := by
      have hi := (inv.contMDiffAt (k.open_target.mem_nhds ht'.1.1)).comp t
        (ContinuousLinearMap.fst ℝ E F).contDiff.contMDiff.contMDiffAt
      exact ((hc.contMDiffAt (b.open_source.mem_nhds hb)).comp t hi).prodMk_space
        (ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff.contMDiffAt
    let r := e.trans (b.prod l)
    have hr : g t ∈ r.target := by
      refine ⟨⟨b.map_source hb,ht'.1.2⟩,?_⟩
      change (b.symm (b (k.symm t.1)),l.symm t.2) ∈ e.target
      rw [b.left_inv hb]; exact ht'.2
    have hd : ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ r.symm r.target :=
      tr.inverse_smooth (k.symm t.1) y₀ |>.mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hd.contMDiffAt (r.open_target.mem_nhds hr)).comp t hg).congr_of_eventuallyEq
    have h := (k.continuousAt_symm ht'.1.1).comp (continuousAt_fst (p := t))
    filter_upwards [h.preimage_mem_nhds (b.open_source.mem_nhds hb)] with z hz
    change e.symm (k.symm z.1,l.symm z.2) = e.symm (b.symm (b (k.symm z.1)),l.symm z.2)
    change k.symm z.1 ∈ b.source at hz
    rw [b.left_inv hz]

/-- Lift a prescribed base atlas to smooth product coordinates on the
total space, retaining the original chart index. -/
theorem bundle_atlas {ι : Type*} (k : ι → OpenPartialHomeomorph N E)
    (cover : ∀ s, ∃ i, s ∈ (k i).source)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (k i) (k i).source)
    (inv : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (k i).symm (k i).target) :
    ∃ (idx : Z → ι) (c : Z → OpenPartialHomeomorph Z (E × F)),
      (∀ x, x ∈ (c x).source) ∧
      (∀ x, ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ (c x) (c x).source) ∧
      (∀ x, ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ (c x).symm (c x).target) ∧
      (∀ x y, y ∈ (c x).source → P.f y ∈ (k (idx x)).source) ∧
      (∀ x y, y ∈ (c x).source → (c x y).1 = k (idx x) (P.f y)) := by
  choose idx hidx using (fun x => cover (P.f x))
  choose U e hs tr using (fun x => P.locallyTrivial (P.f x))
  let y (x : Z) := (e x x).2
  let c (x : Z) := (e x).trans ((k (idx x)).prod (chartAt F (y x)))
  have h (x : Z) := product_smooth P (tr x) (k (idx x)) (y x) (reg _) (inv _)
  refine ⟨idx,c,?_,fun x => (h x).1,fun x => (h x).2,?_,?_⟩
  · intro x
    have he : x ∈ (e x).source := by rw [(tr x).source_eq]; exact hs x
    refine ⟨he,?_,mem_chart_source F (y x)⟩
    change (e x x).1 ∈ (k (idx x)).source
    rw [(tr x).over_base _ he]
    exact hidx x
  · intro x z hz
    rw [← (tr x).over_base _ hz.1]
    exact hz.2.1
  · intro x z hz
    exact congrArg (k (idx x)) ((tr x).over_base _ hz.1)

end NonlinearBKNMorphism.Coupling.Global
