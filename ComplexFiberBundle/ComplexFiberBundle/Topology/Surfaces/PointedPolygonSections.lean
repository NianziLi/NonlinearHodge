import ComplexFiberBundle.Topology.Surfaces.PrincipalSectionComparison
import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Pointed sections over the actual edge graph and characteristic disk.
Right multiplication along a lifted stalk corrects its endpoint without
changing its projection. -/
noncomputable section
open Set Filter
open scoped Topology unitInterval
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open NzLean.HolomorphicConnections.PolygonEdgePresentation
  (Rose vtx Letter Isolated endA endB)
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {ι S G E : Type} [TopologicalSpace S] [TopologicalSpace E]
    [Group G] [TopologicalSpace G]
    (Z : FiberBundleCore ι S G)

private theorem chartContinuity {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A → B} {a : A}
    (c : OpenPartialHomeomorph B C) (h : ∀ᶠ x in 𝓝 a, f x ∈ c.source)
    (hc : ContinuousAt (c ∘ f) a) : ContinuousAt f a := by
  have hd := c.continuousAt_symm (c.map_source h.self_of_nhds)
  apply (hd.comp (f := c ∘ f) hc).congr
  filter_upwards [h] with x hx
  exact c.left_inv hx

omit [Group G] in
/-- The identity on geometric points is continuous from the horizontal
covering topology to the ordinary bundle topology. -/
theorem plaqueProjection_continuous (flat : Flat Z) :
    Continuous (originalPoints Z flat) := by
  let W := horizontalCore Z flat
  let e := originalPoints Z flat
  rw [continuous_iff_continuousAt]
  intro x
  let i := W.indexAt (W.proj x)
  have hx : x ∈ (W.localTriv i).source := W.mem_baseSet_at _
  have hc := (W.localTriv i).toOpenPartialHomeomorph.continuousAt hx
  have ht : ∀ᶠ y in 𝓝 x, e y ∈ (Z.localTriv i).source :=
    (W.localTriv i).toOpenPartialHomeomorph.open_source.mem_nhds hx
  apply chartContinuity (Z.localTriv i).toOpenPartialHomeomorph ht
  have hpoint : Continuous (Plaque.point : Plaque G → G) := continuous_of_discreteTopology
  exact hc.fst.prodMk (hpoint.continuousAt.comp hc.snd)


section Disks

local notation "K" => (Subtype (· ∈ Metric.closedBall (0:ℂ) 1))

/-- The closed disk lifts from any prescribed point, including points of its boundary. -/
theorem roundDiskLift {p : E → S} (hp : IsCoveringMap p)
    (F : C(K,S)) (a : K) (u : E) (hu : p u = F a) :
    ∃ D : C(K,E), (∀ z, p (D z) = F z) ∧ D a = u := by
  let : ContractibleSpace K := (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨a.val,a.property⟩
  let : LocallyPathConnectedSpace K := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
  obtain ⟨D,⟨h₀,hD⟩,_⟩ := hp.existsUnique_continuousMap_lifts F a u hu
  exact ⟨D,fun z => congrFun hD z,h₀⟩

omit [Group G] in
/-- Pull the horizontal section on the covering space back to the lifted disk. -/
theorem roundDiskSection {p : E → S} (hp : IsCoveringMap p)
    (F : C(K,S)) (a : K) (u : E) (hu : p u = F a)
    (rho : E → Z.TotalSpace) (hc : Continuous rho) (hs : HorizontalSection Z p rho) :
    ∃ δ : C(K,Z.TotalSpace), (∀ z, Z.proj (δ z) = F z) ∧ δ a = rho u := by
  obtain ⟨D,hD,h₀⟩ := roundDiskLift hp F a u hu
  exact ⟨⟨rho ∘ D,hc.comp D.continuous⟩,fun z => (hs.1 _).trans (hD z),congrArg rho h₀⟩

omit [Group G] in
/-- The flat charts alone also supply a pointed section on a closed disk. -/
theorem flatDiskSection (flat : Flat Z) (F : C(K,S)) (a : K)
    (v : Z.TotalSpace) (hv : Z.proj v = F a) :
    ∃ δ : C(K,Z.TotalSpace), (∀ z, Z.proj (δ z) = F z) ∧ δ a = v := by
  let e := originalPoints Z flat
  obtain ⟨D,hD,h₀⟩ := roundDiskLift (horizontal_isCoveringMap Z flat) F a (e.symm v) hv
  exact ⟨⟨e ∘ D,(plaqueProjection_continuous Z flat).comp D.continuous⟩,
    hD,(congrArg e h₀).trans (e.apply_symm_apply v)⟩

end Disks

section Stalks

variable [IsTopologicalGroup G] [PathConnectedSpace G]

/-- Correct the endpoint of a horizontal lift by a path in the structure group. -/
theorem sectionOverInterval (flat : Flat Z) (principal : PrincipalChanges Z)
    (γ : C(I,S)) (v w : Z.TotalSpace) (hv : Z.proj v = γ 0) (hw : Z.proj w = γ 1) :
    ∃ l : C(I,Z.TotalSpace), (∀ t, Z.proj (l t) = γ t) ∧ l 0 = v ∧ l 1 = w := by
  let e := originalPoints Z flat
  let z₀ := e.symm v
  let p := (horizontalCore Z flat).proj
  have hp : IsCoveringMap p := horizontal_isCoveringMap Z flat
  have h₀ : γ 0 = p z₀ := hv.symm
  let l := hp.liftPath γ z₀ h₀
  let c : C(I,Z.TotalSpace) := ⟨e ∘ l,(plaqueProjection_continuous Z flat).comp l.continuous⟩
  have hc (t : I) : Z.proj (c t) = γ t := congrFun (hp.liftPath_lifts γ z₀ h₀) t
  have hc₀ : c 0 = v := (congrArg e (hp.liftPath_zero γ z₀ h₀)).trans (e.apply_symm_apply v)
  let a := PathConnectedSpace.somePath (1:G) (difference Z (c 1) w)
  refine ⟨⟨fun t => actRight Z (c t) (a t),
    continuous_actRight Z principal c a.toContinuousMap⟩,hc,?_,?_⟩
  · change actRight Z (c 0) (a 0) = v
    rw [a.source,right_one,hc₀]
  change actRight Z (c 1) (a 1) = w
  rw [a.target]
  exact difference_spec Z ((hc 1).trans hw.symm)

private def sectionOnRose {A : Type} (v : Z.TotalSpace)
    (b : Isolated A → Z.TotalSpace) (l : Isolated (A × Bool) → C(I,Z.TotalSpace)) :
    Rose A → Z.TotalSpace
  | .l _ => v
  | .r e => b e
  | .m z t _ _ => l z t

omit [Group G] [IsTopologicalGroup G] [PathConnectedSpace G] in
private theorem sectionOnBand {A : Type} (v : Z.TotalSpace)
    (b : Isolated A → Z.TotalSpace) (l : Isolated (A × Bool) → C(I,Z.TotalSpace))
    (hl : ∀ z, l z 0 = v ∧ l z 1 = b (endB A z))
    (z : Isolated (A × Bool)) (t : I) :
    sectionOnRose Z v b l (PolygonEdgePresentation.Tube.band (endA A) (endB A) (z,t)) =
      l z t := by
  by_cases h₀ : t = 0
  · subst t
    rw [PolygonEdgePresentation.Tube.bandZero]
    exact (hl z).1.symm
  by_cases h₁ : t = 1
  · subst t
    rw [PolygonEdgePresentation.Tube.bandOne]
    exact (hl z).2.symm
  rw [PolygonEdgePresentation.Tube.bandMid _ _ _ _ h₀ h₁]
  rfl

/-- A based section over the actual edge graph. Both stalks of each letter
are lifted with the same endpoint above the midpoint. -/
theorem roseSection (flat : Flat Z) (principal : PrincipalChanges Z)
    {g : ℕ} {s : S} (W : C(Rose (Letter g), S)) (hW : W (vtx (Letter g)) = s)
    (v : {v : Z.TotalSpace // Z.proj v = s}) :
    ∃ τ : C(Rose (Letter g),Z.TotalSpace), (∀ y, Z.proj (τ y) = W y) ∧
      τ (vtx (Letter g)) = v.val := by
  let b (e : Isolated (Letter g)) : Z.TotalSpace :=
    ⟨W (PolygonEdgePresentation.Tube.r e),(1 : G)⟩
  let γ (z : Isolated (Letter g × Bool)) :=
    W.comp (PolygonEdgePresentation.Tube.span (endA (Letter g)) (endB (Letter g)) z)
  have hv : Z.proj v.val = W (vtx (Letter g)) := v.property.trans hW.symm
  have hl (z : Isolated (Letter g × Bool)) :
      ∃ l : C(I,Z.TotalSpace), (∀ t, Z.proj (l t) = γ z t) ∧
        l 0 = v.val ∧ l 1 = b (endB (Letter g) z) := by
    refine sectionOverInterval Z flat principal (γ z) v.val (b _) ?_ ?_
    · rw [show γ z 0 = W (vtx (Letter g)) by
        unfold γ
        rw [ContinuousMap.comp_apply,PolygonEdgePresentation.Tube.spanZero]
        rfl]
      exact hv
    unfold γ
    rw [ContinuousMap.comp_apply,PolygonEdgePresentation.Tube.spanOne]
  choose l hproj hend using hl
  let τ := sectionOnRose Z v.val b l
  have hc : Continuous τ := by
    apply PolygonEdgePresentation.Tube.test
    · exact continuous_of_discreteTopology
    · exact continuous_of_discreteTopology
    let d : C(Isolated (Letter g × Bool),C(I,Z.TotalSpace)) := ⟨l,continuous_of_discreteTopology⟩
    have he : (fun p => τ (PolygonEdgePresentation.Tube.band (endA (Letter g))
        (endB (Letter g)) p)) = ⇑d.uncurry :=
      funext fun p => sectionOnBand Z v.val b l hend p.1 p.2
    rw [he]
    exact d.uncurry.continuous
  refine ⟨⟨τ,hc⟩,?_,rfl⟩
  intro y
  cases y with
  | l a =>
    rcases a with ⟨⟨⟩⟩
    exact hv
  | r e => rfl
  | m z t h₀ h₁ =>
    have he := hproj z t
    change Z.proj (l z t) =
      W (PolygonEdgePresentation.Tube.band (endA (Letter g)) (endB (Letter g)) (z,t)) at he
    rw [PolygonEdgePresentation.Tube.bandMid _ _ _ _ h₀ h₁] at he
    exact he

end Stalks

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
end
