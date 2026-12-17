import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldTransition
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # The complex structure of the underlying real tangent bundle

The derivative of a complex coordinate change is complex linear even
when viewed as a real derivative. This makes multiplication by `I`
smooth on real tangent vectors varying along any smooth map.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2200000

attribute [local instance] Submersion.underlyingRealManifold

universe u
variable {M : ComplexManifold.{u}}

local notation "IX" => 𝓘(ℝ,M.model)
local notation "JX" => 𝓘(ℂ,M.model)
local notation "TX" => (ModelWithCorners.tangent IX)

/-- The preferred real tangent coordinates on the underlying manifold
respect complex scalar multiplication. -/
theorem tangentCoordChange_complex_smul {y z : M.carrier}
    (hy : y ∈ (chartAt M.model z).source) (c : ℂ) (v : M.model) :
    tangentCoordChange IX y z y (c • v) = c • tangentCoordChange IX y z y v := by
  have hd := (mdifferentiable_chart (I := JX) z).mdifferentiableAt hy
  have he := (ChernConnection.mfderiv_real_of_holomorphic hd).mfderiv
  rw [mfderiv_chartAt_eq_tangentCoordChange hy, mfderiv_chartAt_eq_tangentCoordChange hy] at he
  rw [he]
  exact map_smul (tangentCoordChange JX y z y) c v

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P] {x : P} {f : P → M.carrier}
  {v w : ∀ t : P, TangentSpace 𝓘(ℝ,M.model) (f t)}

theorem tangent_smooth_along_iff :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX M.carrier)) x ↔
      ContMDiffAt I IX ∞ f x ∧ ContMDiffAt I IX ∞
        (fun t => tangentCoordChange IX (f t) (f x) (f t) (w t)) x :=
  Bundle.contMDiffAt_totalSpace

/-- Smoothness of a family of real tangent vectors is preserved by
multiplication by any fixed complex scalar. -/
theorem tangent_complex_smul_smooth_along (c : ℂ)
    (hw : ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX M.carrier)) x) :
    ContMDiffAt I TX ∞
      (fun t => (⟨f t,c • (show M.model from w t)⟩ : TangentBundle IX M.carrier)) x := by
  erw [tangent_smooth_along_iff] at hw ⊢
  refine ⟨hw.1, ?_⟩
  let L := (c • ContinuousLinearMap.id ℂ M.model).restrictScalars ℝ
  apply (L.contMDiffAt.comp x hw.2).congr_of_eventuallyEq
  filter_upwards [hw.1.continuousAt
    ((chartAt M.model (f x)).open_source.mem_nhds (mem_chart_source _ _))] with t ht
  exact tangentCoordChange_complex_smul ht c (w t)

/-- The almost complex structure is smooth along arbitrary parameter families. -/
theorem tangent_I_smooth_along
    (hw : ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX M.carrier)) x) :
    ContMDiffAt I TX ∞
      (fun t => (⟨f t,Complex.I • (show M.model from w t)⟩ : TangentBundle IX M.carrier)) x :=
  tangent_complex_smul_smooth_along Complex.I hw

theorem tangent_add_smooth_along
    (hv : ContMDiffAt I TX ∞ (fun t => (⟨f t,v t⟩ : TangentBundle IX M.carrier)) x)
    (hw : ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX M.carrier)) x) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,v t + w t⟩ : TangentBundle IX M.carrier)) x := by
  rw [tangent_smooth_along_iff] at hv hw ⊢
  refine ⟨hw.1, (hv.2.add hw.2).congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun t => map_add (tangentCoordChange IX (f t) (f x) (f t)) (v t) (w t)

theorem tangent_sub_smooth_along
    (hv : ContMDiffAt I TX ∞ (fun t => (⟨f t,v t⟩ : TangentBundle IX M.carrier)) x)
    (hw : ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX M.carrier)) x) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,v t - w t⟩ : TangentBundle IX M.carrier)) x := by
  rw [tangent_smooth_along_iff] at hv hw ⊢
  refine ⟨hw.1, (hv.2.sub hw.2).congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun t => map_sub (tangentCoordChange IX (f t) (f x) (f t)) (v t) (w t)

theorem tangent_smul_smooth_along {c : P → ℝ} (hc : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ c x)
    (hw : ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX M.carrier)) x) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,c t • w t⟩ : TangentBundle IX M.carrier)) x := by
  rw [tangent_smooth_along_iff] at hw ⊢
  refine ⟨hw.1, (hc.smul hw.2).congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun t => map_smul (tangentCoordChange IX (f t) (f x) (f t)) (c t) (w t)

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
