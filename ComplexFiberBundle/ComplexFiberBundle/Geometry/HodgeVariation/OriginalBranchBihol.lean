import ComplexFiberBundle.Geometry.HodgeVariation.OriginalRelativeCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι μ : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t))))

local notation "F₀" => (ℂ × Z)

variable (δ : Model.Index.{u,v,w} D hg)

/-- The actual pullback on a single smooth type. The fixed-fiber
equivalence is the recharting followed by the given marked curve map. -/
def OriginalBranchComparison (O : FiniteSlices (ambient hg c δ))
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t)))) :
    Prop :=
  let J := (rechartBranch hg c φ a d h δ).trans (branchEquiv hg c φ a δ)
  let F := fun z => (J z).val.1
  (∀ x, (F x).1 = φ x.1 ∧ (J x).val.2 = x.1) ∧
  (∀ T q, originalBranch hg a d δ M T q → marked hg c δ O T (F ∘ q)) ∧
  QuotientHol (originalBranch hg a d δ M) (marked hg c δ O) F ∧
  (∀ (T : Parameter) (v : T.Pts → product hg c φ δ),
    M.plots T (fun t => (v t).val.2) →
    marked hg c δ O T (fun t => (v t).val.1) →
      originalBranch hg a d δ M T (J.symm ∘ v)) ∧
  ∀ t : U,
    let K := (h.goodFiber F₀ (moved hg a δ t).A H e).trans (fixed hg c φ a δ t)
    (∀ x, F ⟨t,x⟩ = ⟨φ t,K x⟩) ∧
    (∀ T q, fiberPlots F₀ (moved hg a δ t).A (d t) H e T q →
      markedFiber hg c δ (φ t) T (K ∘ q)) ∧
    (∀ T q, markedFiber hg c δ (φ t) T q →
      fiberPlots F₀ (moved hg a δ t).A (d t) H e T (K.symm ∘ q))

theorem original_branch_bihol (O : FiniteSlices (ambient hg c δ))
    (hφ : ComplexBase.Hol M N φ)
    (hs : OriginalFibration hg a d δ M)
    (hO : CenterCharts hg c δ O N)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t)))) :
    OriginalBranchComparison hg c φ a d δ O h := by
  unfold OriginalBranchComparison
  intro J F
  obtain ⟨R,hr,hw,he⟩ := centered_atlas hg c δ O hO
  have hm : marked hg c δ R = marked hg c δ O := by unfold marked; rw [he]
  have hu := original_relative hg c φ a d δ hs h
  have hf : ∀ T q, originalBranch hg a d δ M T q → marked hg c δ O T (F ∘ q) := by
    intro T q hq
    rw [← hm]
    exact marked_forward hg c φ a δ R hφ hu hr hw T _
      (h.regular_hol F₀ (V := fun t => (moved hg a δ t).Total)
        (fun t => (moved hg a δ t).A) H e T _ hq)
  refine ⟨fun _ => ⟨rfl,rfl⟩,hf,quotientHol_of_families _ hf,?_,?_⟩
  · intro T v hv hp
    rw [← hm] at hp
    exact h.symm.regular_hol F₀ (V := fun t => (moved hg a δ t).Total)
      (fun t => (moved hg a δ t).A) H e T _
      (marked_inverse hg c φ a δ R hφ hr hw T v hp hv)
  · intro t K
    obtain ⟨hp,hq⟩ := fiberMap_bihol F₀ (Model.representative δ).A (c (φ t)) H e (a t)
    exact ⟨fun _ => rfl,
      fun T q hq => hp T _ (h.good_map F₀ (moved hg a δ t).A H e T q hq),
      fun T q hu => h.symm.good_map F₀ (moved hg a δ t).A H e T _ (hq T q hu)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
