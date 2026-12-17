import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkingSlice
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Smooth horizontal lifts in a local Betti marking

A horizontal lift in product coordinates pairs the base tangent vector
with the zero tangent vector in the Betti factor. The tangent map of the
inverse chart returns it to the total space.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalMarking

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2200000

universe u

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : LocalMarking D V)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IB IV)
local notation "TB" => (ModelWithCorners.tangent IB)
local notation "TV" => (ModelWithCorners.tangent IV)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)

/-- The horizontal splitting is the inverse product differential
evaluated on a vector with zero Betti component. -/
theorem lift_inverse_derivative {x : D.total.carrier} (hx : x ∈ M.chart.source) (μ : S.model) :
    (M.lift hx).val μ = mfderiv IP IX M.chart.symm (D.projection x, M.betti x) (μ,0) := by
  have hs : MDifferentiableAt IB IP (fun s => (s, M.betti x)) (D.projection x) :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hi := (M.inverse _ (M.slice_mem hx)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (D.projection x) hi hs μ
  rw [mfderiv_prod_left] at h
  exact h

variable [IsManifold 𝓘(ℝ,D.total.model) ∞ D.total.carrier] [IsManifold 𝓘(ℝ,S.model) ∞ S.carrier]

/-- The lift is smooth in a family of points and base tangent vectors,
including families that do not come from a vector field on the base. -/
theorem lift_smooth_along {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] {p : P} {f : P → D.total.carrier}
    {u : ∀ t, TangentSpace IB (D.projection (f t))}
    {w : ∀ t, TangentSpace IX (f t)}
    (hf : ContMDiffAt I IX ∞ f p)
    (hu : ContMDiffAt I TB ∞
      (fun t => (⟨D.projection (f t),u t⟩ : TangentBundle IB S.carrier)) p)
    (hw : ∀ᶠ t in 𝓝 p, ∃ ht : f t ∈ M.chart.source, w t = (M.lift ht).val (u t)) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX D.total.carrier)) p := by
  obtain ⟨hp, _⟩ := hw.self_of_nhds
  let swap := (equivTangentBundleProd IB S.carrier IV V).symm
  let W : P → TangentBundle IP (S.carrier × V) :=
    fun t => swap (⟨D.projection (f t),u t⟩, ⟨M.betti (f t),0⟩)
  let T := tangentMapWithin IP IX M.chart.symm M.chart.target
  have hzero : ContMDiffAt I TV ∞
      (fun t => (⟨M.betti (f t),0⟩ : TangentBundle IV V)) p :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace IV : V → Type _) _).comp p
      ((M.betti_smooth hp).comp p hf)
  have hW : ContMDiffAt I TP ∞ W p :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).contMDiffAt.comp p (hu.prodMk hzero)
  have hi : ContMDiffOn IP IX ∞ M.chart.symm M.chart.target :=
    fun z hz => (M.inverse z hz).contMDiffWithinAt
  have op : IsOpen (Bundle.TotalSpace.proj ⁻¹' M.chart.target : Set (TangentBundle IP _)) :=
    M.chart.open_target.preimage (FiberBundle.continuous_proj _ _)
  have mem : W p ∈ (Bundle.TotalSpace.proj ⁻¹' M.chart.target : Set (TangentBundle IP _)) :=
    M.slice_mem hp
  have hT : ContMDiffAt TP TX ∞ T (W p) :=
    (hi.contMDiffOn_tangentMapWithin (by simp) M.chart.open_target.uniqueMDiffOn).contMDiffAt
      (op.mem_nhds mem)
  apply (hT.comp p hW).congr_of_eventuallyEq
  filter_upwards [hw] with t ht
  obtain ⟨ht, he⟩ := ht
  refine Bundle.TotalSpace.ext (M.slice_through ht).symm (heq_of_eq ?_)
  change w t = mfderivWithin IP IX M.chart.symm M.chart.target
    (D.projection (f t), M.betti (f t)) (u t,0)
  erw [mfderivWithin_of_mem_nhds (M.chart.open_target.mem_nhds (M.slice_mem ht)), he,
    M.lift_inverse_derivative ht]

/-- The horizontal lift of a smooth local base vector field is smooth. -/
theorem lift_smooth {x : D.total.carrier}
    {u : ∀ s : S.carrier, TangentSpace IB s}
    {w : ∀ y : D.total.carrier, TangentSpace IX y}
    (hu : ContMDiffAt IB TB ∞ (fun s => (⟨s,u s⟩ : TangentBundle IB S.carrier))
      (D.projection x))
    (hw : ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ M.chart.source, w y = (M.lift hy).val (u (D.projection y))) :
    ContMDiffAt IX TX ∞ (fun y => (⟨y,w y⟩ : TangentBundle IX D.total.carrier)) x := by
  obtain ⟨hx, _⟩ := hw.self_of_nhds
  have hproj : ContMDiffAt IX IB ∞ D.projection x := by
    apply (contMDiffAt_fst.comp x (M.forward x hx)).congr_of_eventuallyEq
    filter_upwards [M.chart.open_source.mem_nhds hx] with y hy
    exact (M.over y hy).symm
  exact M.lift_smooth_along (f := id) (u := fun y => u (D.projection y)) (w := w)
    contMDiffAt_id (hu.comp x hproj) hw

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalMarking
