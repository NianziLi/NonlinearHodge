import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleCompatiblePatch

/-! # Local coordinates on a fiber of the Betti marking

Freeze the base point in the product chart. The Betti coordinate is
a local inverse on the fiber, and its differential separates vertical
vectors.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.BettiPatch

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1600000

universe u v

attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : BettiPatch D V) {x : D.total.carrier} (hx : x ∈ P.marking.chart.source)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)

/-- Parametrize the fiber through x using Betti coordinates. -/
def fiberA (x : D.total.carrier) (z : V) : D.total.carrier :=
  P.marking.chart.symm (D.projection x, z)

include hx

theorem fiberA_through : P.fiberA x (P.marking.betti x) = x :=
  P.marking.slice_through hx

/-- On the fiber, recovering a nearby point from its Betti coordinate
uses the same inverse chart. -/
theorem fiberA_back :
    ∀ᶠ y in 𝓝 x, D.projection y = D.projection x → P.fiberA x (P.marking.betti y) = y := by
  filter_upwards [P.marking.chart.open_source.mem_nhds hx] with y hy
  intro he
  unfold fiberA
  rw [← he]
  exact P.fiberA_through hy

/-- Near the marked point the slice stays in the fiber, and its
derivative is a right inverse of the Betti differential. -/
theorem fiberA_local :
    ∀ᶠ z in 𝓝 (P.marking.betti x), ContMDiffAt IV IX ∞ (P.fiberA x) z ∧
      D.projection (P.fiberA x z) = D.projection x ∧
      ∀ u : V, P.db (P.fiberA x z) (mfderiv IV IX (P.fiberA x) z u) = u := by
  have hc : Continuous (fun z : V => (D.projection x,z)) := continuous_const.prodMk continuous_id
  have ht := P.marking.chart.open_target.preimage hc
  filter_upwards [ht.mem_nhds (P.marking.slice_mem hx)] with z hz
  have hm : P.fiberA x z ∈ P.marking.chart.source := P.marking.chart.map_target hz
  have he : P.marking.chart (P.fiberA x z) = (D.projection x,z) := P.marking.chart.right_inv hz
  have smooth : ContMDiffAt IV IX ∞ (P.fiberA x) z :=
    (P.marking.inverse _ hz).comp (f := fun t => (D.projection x,t)) z
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨smooth, (P.marking.over _ hm).symm.trans (congrArg Prod.fst he), ?_⟩
  have hi : P.marking.betti ∘ P.fiberA x =ᶠ[𝓝 z] id := by
    filter_upwards [ht.mem_nhds hz] with t ht'
    exact congrArg Prod.snd (P.marking.chart.right_inv ht')
  intro u
  have dh := (P.marking.betti_smooth hm).mdifferentiableAt (by simp)
  have df := smooth.mdifferentiableAt (by simp)
  have H := mfderiv_comp_apply z dh df u
  rw [hi.mfderiv_eq (I := IV) (I' := IV), mfderiv_id] at H
  exact H.symm

/-- The Betti differential is injective on the native vertical tangent. -/
theorem db_injective (v w : NativeVertical D x) (he : P.db x v.val = P.db x w.val) :
    v = w := by
  have vertical (u : NativeVertical D x) : mfderiv IX IB D.projection x u.val = 0 := by
    rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)).mfderiv]
    exact u.property
  apply Subtype.ext
  apply P.marking.derivative_injective hx
  erw [P.marking.derivative_coordinates hx, P.marking.derivative_coordinates hx,
    vertical v, vertical w]
  exact Prod.ext rfl he

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.BettiPatch
