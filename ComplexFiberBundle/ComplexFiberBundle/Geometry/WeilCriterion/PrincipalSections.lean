import ComplexFiberBundle.Geometry.WeilCriterion.CompactLift
import ComplexFiberBundle.Topology.Surfaces.PointedPolygonSections

/-! Sections on the disk and the one-skeleton of a surface, for arbitrary
principal changes of charts. -/

noncomputable section
open Set
open scoped unitInterval
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open NzLean.HolomorphicConnections.PolygonEdgePresentation
  (Rose vtx Letter Isolated endA endB)
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

variable {ι S G X : Type} [TopologicalSpace S] [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Z : FiberBundleCore ι S G)

/-- A constant right translation puts the section through the chosen point. -/
theorem principalPointedSection [CompactSpace X] [T2Space X] [ContractibleSpace X]
    (principal : PrincipalChanges Z) (F : C(X,S)) (a : X)
    (v : Z.TotalSpace) (hv : Z.proj v = F a) :
    ∃ δ : C(X,Z.TotalSpace), (∀ z, Z.proj (δ z) = F z) ∧ δ a = v := by
  obtain ⟨l,hl⟩ := compact_contractible_lift Z F
  let g := difference Z (l a) v
  exact ⟨⟨fun x => actRight Z (l x) g,
    continuous_actRight Z principal l (ContinuousMap.const X g)⟩,
    hl,difference_spec Z ((hl a).trans hv.symm)⟩

/-- The prescribed point can be anywhere in the disk, including its rim. -/
theorem principalDiskSection (principal : PrincipalChanges Z)
    (F : C(Metric.closedBall (0:ℂ) 1,S)) (a : Metric.closedBall (0:ℂ) 1)
    (v : Z.TotalSpace) (hv : Z.proj v = F a) :
    ∃ δ : C(Metric.closedBall (0:ℂ) 1,Z.TotalSpace),
      (∀ z, Z.proj (δ z) = F z) ∧ δ a = v := by
  let : ContractibleSpace (Metric.closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨a.val,a.property⟩
  exact principalPointedSection Z principal F a v hv

variable [PathConnectedSpace G]

/-- On an interval both endpoint values can be prescribed. -/
theorem principalIntervalSection (principal : PrincipalChanges Z)
    (γ : C(I,S)) (v w : Z.TotalSpace) (hv : Z.proj v = γ 0) (hw : Z.proj w = γ 1) :
    ∃ l : C(I,Z.TotalSpace), (∀ t, Z.proj (l t) = γ t) ∧ l 0 = v ∧ l 1 = w := by
  let : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨c,hc,hc₀⟩ := principalPointedSection Z principal γ 0 v hv
  let a := PathConnectedSpace.somePath (1:G) (difference Z (c 1) w)
  refine ⟨⟨fun t => actRight Z (c t) (a t),
    continuous_actRight Z principal c a.toContinuousMap⟩,hc,?_,?_⟩
  · change actRight Z (c 0) (a 0) = v
    rw [a.source,right_one,hc₀]
  change actRight Z (c 1) (a 1) = w
  rw [a.target]
  exact difference_spec Z ((hc 1).trans hw.symm)

private def liftOnRose {A : Type} (v : Z.TotalSpace)
    (b : Isolated A → Z.TotalSpace) (l : Isolated (A × Bool) → C(I,Z.TotalSpace)) :
    Rose A → Z.TotalSpace
  | .l _ => v
  | .r e => b e
  | .m z t _ _ => l z t

omit [Group G] [IsTopologicalGroup G] [PathConnectedSpace G] in
private theorem liftOnBand {A : Type} (v : Z.TotalSpace)
    (b : Isolated A → Z.TotalSpace) (l : Isolated (A × Bool) → C(I,Z.TotalSpace))
    (hl : ∀ z, l z 0 = v ∧ l z 1 = b (endB A z))
    (z : Isolated (A × Bool)) (t : I) :
    liftOnRose Z v b l (PolygonEdgePresentation.Tube.band (endA A) (endB A) (z,t)) =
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
theorem principalRoseSection (principal : PrincipalChanges Z)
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
    refine principalIntervalSection Z principal (γ z) v.val (b _) ?_ ?_
    · rw [show γ z 0 = W (vtx (Letter g)) by
        unfold γ
        rw [ContinuousMap.comp_apply,PolygonEdgePresentation.Tube.spanZero]
        rfl]
      exact hv
    unfold γ
    rw [ContinuousMap.comp_apply,PolygonEdgePresentation.Tube.spanOne]
  choose l hproj hend using hl
  let τ := liftOnRose Z v.val b l
  have hc : Continuous τ := by
    apply PolygonEdgePresentation.Tube.test
    · exact continuous_of_discreteTopology
    · exact continuous_of_discreteTopology
    let d : C(Isolated (Letter g × Bool),C(I,Z.TotalSpace)) := ⟨l,continuous_of_discreteTopology⟩
    have he : (fun p => τ (PolygonEdgePresentation.Tube.band (endA (Letter g))
        (endB (Letter g)) p)) = ⇑d.uncurry :=
      funext fun p => liftOnBand Z v.val b l hend p.1 p.2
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

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
end
