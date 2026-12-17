import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingFrameRefinement

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [NormedAddCommGroup F] [NormedSpace ℂ F]


namespace FrameSelection

theorem center_eq (X : FrameSelection T A D H c fr t₀)
    {J : ι → Coord T.dim × E → E →L[ℝ] E}
    {Φ : ι → Coord T.dim × E → E →L[ℝ] Z}
    (h : X.Identifies J Φ u) (i : ι) (x : E) (hx : x ∈ ((A t₀).c i).target)
    (y : E) :
    J i (t₀.val,x) y = (u t₀).J i x y ∧
    Φ i (t₀.val,x) y = (u t₀).Φ i x y := by
  let f := X.transport t₀ X.Y.R.mem i i
  have he : f =ᶠ[𝓝 x] id := by
    filter_upwards [((A t₀).c i).open_target.eventually_mem hx] with w hw
    change (A t₀).c i (X.Y.R.f t₀ X.Y.R.mem (((A t₀).c i).symm w)) = w
    rw [X.Y.R.identity,((A t₀).c i).right_inv hw]
  have hh := (h t₀ X.Y.R.mem i i x hx (by
    rw [X.Y.R.identity];exact ((A t₀).c i).map_target hx)).2 y
  change fderiv ℝ f x (J i (t₀.val,x) y) = (u t₀).J i (f x) (fderiv ℝ f x y) ∧
    (u t₀).Φ i (f x) (fderiv ℝ f x y) = Φ i (t₀.val,x) y at hh
  rw [he.fderiv_eq,he.self_of_nhds,fderiv_id] at hh
  exact ⟨hh.1,hh.2.symm⟩

end FrameSelection

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
