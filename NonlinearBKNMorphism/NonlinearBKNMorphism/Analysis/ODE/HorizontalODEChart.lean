import NonlinearBKNMorphism.Analysis.ODE.LocalHorizontalODE
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Horizontal path lifting from coordinate equations -/

noncomputable section
open Set Filter Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.ProperHorizontalLift

variable {F E H S X : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
variable (π : X → S) (γ : ℝ → S) (v : (t : ℝ) → (x : X) → ℝ →L[ℝ] TangentSpace I x)

/-- A fiber coordinate near an initial condition and the horizontal equation
in that coordinate. Decoding stays over the given base path and sends
the time-plus-velocity tangent to the horizontal velocity. -/
structure HorizontalChart (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ℝ × X) where
  coord : ℝ × X → F
  coordContinuous : ContinuousWithinAt coord (pathGraph π γ) q
  decode : ℝ × F → X
  domain : Set (ℝ × F)
  domain_nhds : domain ∈ 𝓝 (q.1,coord q)
  inverse : ∀ᶠ r in 𝓝[pathGraph π γ] q, decode (r.1,coord r) = r.2
  base : ∀ u ∈ domain, π (decode u) = γ u.1
  field : ℝ × F → F
  smooth : ContDiffAt ℝ 1 field (q.1,coord q)
  decodeRegular : ∀ u ∈ domain, MDifferentiableAt 𝓘(ℝ,ℝ × F) I decode u
  horizontal : ∀ u ∈ domain, (mfderiv 𝓘(ℝ,ℝ × F) I decode u).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight (field u))) =
        v u.1 (decode u)

theorem localExistence_of_horizontalCharts
    (charts : ∀ q ∈ pathGraph π γ, Nonempty (HorizontalChart π γ v F q)) :
    LocalHorizontalExistence π γ v := by
  intro q hq
  obtain ⟨C⟩ := charts q hq
  obtain ⟨N,hN,ε,hε,sol⟩ := coordinate_uniform_existence C.field (q.1,C.coord q) C.smooth C.domain_nhds
  let coords : ℝ × X → ℝ × F := fun r => (r.1,C.coord r)
  have cont : ContinuousWithinAt coords (pathGraph π γ) q :=
    continuous_fst.continuousWithinAt.prodMk C.coordContinuous
  refine ⟨(coords ⁻¹' N) ∩ {r | C.decode (r.1,C.coord r) = r.2},
    inter_mem (cont hN) C.inverse, ε, hε, ?_⟩
  intro r hr b hb _
  obtain ⟨f,hinit,hsol⟩ := sol (coords r) hr.1
  let c : ℝ → X := fun t => C.decode (t, f t)
  refine ⟨c, ?_, ?_⟩
  · change C.decode (r.1,f r.1) = r.2
    exact (congrArg (fun z => C.decode (r.1,z)) hinit).trans hr.2
  intro t ht
  have sub : Icc r.1 b ⊆ Icc r.1 (r.1+ε) := Icc_subset_Icc_right hb.2
  obtain ⟨hf, hdom⟩ := hsol t (sub ht)
  refine ⟨C.base _ hdom, ?_⟩
  have hh := (C.decodeRegular _ hdom).hasMFDerivAt
  have hdt : HasFDerivWithinAt (fun s : ℝ => (s,f s))
      ((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight (C.field (t,f t))))
      (Icc r.1 b) t :=
    (hasFDerivAt_id t).hasFDerivWithinAt.prodMk ((hf.mono sub).hasFDerivWithinAt)
  have chain := hh.comp_hasMFDerivWithinAt t hdt.hasMFDerivWithinAt
  erw [C.horizontal _ hdom] at chain
  exact chain

/-- Compact-fiber completeness for a path covered by smooth horizontal
coordinate ODEs. All short-time and global existence claims follow from
Picard–Lindelöf and compactness. -/
theorem complete_of_horizontalCharts {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    (atlas : ∀ s : S, ∃ e : Bundle.Trivialization Y π, s ∈ e.baseSet)
    (hg : Continuous γ) (charts : ∀ q ∈ pathGraph π γ,
      Nonempty (HorizontalChart π γ v F q)) (x : X) (hx : π x = γ 0) :
    LiftTo π γ v 0 1 x :=
  complete_of_compactFiber atlas γ hg v (localExistence_of_horizontalCharts π γ v charts) x hx

end NonlinearHodge.PaperGeometry.ProperHorizontalLift
