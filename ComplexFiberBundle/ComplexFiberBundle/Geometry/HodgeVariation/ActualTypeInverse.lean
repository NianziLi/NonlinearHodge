import ComplexFiberBundle.Geometry.HodgeVariation.RealizedPullbackInverse

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}

local notation "F₀" => (ℂ × Z)


abbrev intoJoint (δ : Model.Index.{u,v,w} D hg) : src hg c φ a δ → dst hg c δ :=
  comparison F₀ (X := fun _ => S)
    (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A)
      c H e (φ := φ) a

omit [TopologicalSpace U] [TopologicalSpace B] in
/-- The inverse criterion concerns the actual disjoint union bijection
of the marked family and uses the chosen smooth charts on each side.
The vertical test is on its given inverse, with no assumed full extension. -/
theorem total_inverse
    (T : Realization.{l} U) (V : Realization.{l} B)
    (A : ∀ δ : Model.Index.{u,v,w} D hg, Realization.{l} (src hg c φ a δ))
    (C : ∀ δ : Model.Index.{u,v,w} D hg, Realization.{l} (dst hg c δ))
    (hp : ∀ δ, (A δ).Submersive T Sigma.fst)
    (hq : ∀ δ, (C δ).Submersive V Sigma.fst)
    (hφ : T.Hol V φ)
    (hH : ∀ δ, (A δ).Hol (C δ) (intoJoint hg c φ a δ))
    (hi : ∀ δ, Realization.VerticallyHolomorphic (A δ) T (C δ) V Sigma.fst φ
      (branchEquiv hg c φ a δ)) :
    (∀ δ, Realization.InverseHolomorphic (A δ) T (C δ) V Sigma.fst φ
      (branchEquiv hg c φ a δ)) ∧
    ∀ (δ : Model.Index.{u,v,w} D hg) z,
      (allEquiv hg c φ a).symm ⟨δ,z⟩ = ⟨δ,(branchEquiv hg c φ a δ).symm z⟩ := by
  exact ⟨fun δ => Realization.inverse (A δ) T (C δ) V Sigma.fst Sigma.fst φ
    (branchEquiv hg c φ a δ) (fun _ => rfl) (hp δ) (hq δ) hφ (hH δ) (hi δ),fun _ _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
