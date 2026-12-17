import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleCompatiblePatch

/-! # Differentiating a smooth Betti patch

We use the linear product model for the chart value, so that a tangent
vector in these coordinates can be used directly in the energy two-form.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.BettiPatch

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2200000

universe u v

attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : BettiPatch D V) {x : D.total.carrier} {m : LocalVariation.{u,v} D x}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,S.model × V)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)

/-- A compatible chart provides both smooth components of the patch. -/
theorem point_smooth (c : P.Matches m) : ContMDiffAt IX IP ∞ P.point x := by
  have proj : ContMDiffAt IX IB ∞ D.projection x := by
    apply (contMDiffAt_fst.comp x (P.marking.forward x c.mem)).congr_of_eventuallyEq
    filter_upwards [P.marking.chart.open_source.mem_nhds c.mem] with y hy
    exact (P.marking.over y hy).symm
  exact (c.base_smooth.comp x proj).prodMk_space (P.marking.betti_smooth c.mem)

/-- The two coordinates of the differential are the derivative of the
base coordinate applied to the projection and the Betti differential. -/
theorem point_deriv (c : P.Matches m) (w : D.total.model) :
    mfderiv IX IP P.point x w =
      (mfderiv IB IB P.base (D.projection x)
        (TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x w),
        P.db x w) := by
  have hp := (P.point_smooth c).mdifferentiableAt (by simp)
  have hf := mfderiv_comp_apply x differentiableAt_fst.mdifferentiableAt hp w
  have hs := mfderiv_comp_apply x differentiableAt_snd.mdifferentiableAt hp w
  rw [mfderiv_eq_fderiv, fderiv_fst] at hf
  rw [mfderiv_eq_fderiv, fderiv_snd] at hs
  have hd := ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)
  have hb := mfderiv_comp_apply x (c.base_smooth.mdifferentiableAt (by simp))
    hd.mdifferentiableAt w
  rw [hd.mfderiv] at hb
  exact Prod.ext (hf.symm.trans hb) hs.symm

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Q] [ChartedSpace H Q] {p : Q} {f : Q → D.total.carrier}
  {w : ∀ t, TangentSpace 𝓘(ℝ,D.total.model) (f t)}

/-- Applying the differential to a smooth tangent family gives smooth
coordinates in the fixed product model. -/
theorem point_deriv_smooth (near : ∀ᶠ y in 𝓝 (f p), ContMDiffAt IX IP ∞ P.point y)
    (hw : ContMDiffAt I TX ∞ (fun t => (⟨f t,w t⟩ : TangentBundle IX D.total.carrier)) p) :
    ContMDiffAt I IP ∞ (fun t => mfderiv IX IP P.point (f t) (w t)) p := by
  obtain ⟨U, hU, opU, hmem⟩ := mem_nhds_iff.mp near
  let W : Q → TangentBundle IX D.total.carrier := fun t => ⟨f t,w t⟩
  let T := tangentMapWithin IX IP P.point U
  have h : ContMDiffOn IX IP ∞ P.point U :=
    fun _ hy => (hU hy).contMDiffWithinAt
  have op : IsOpen (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle IX _)) :=
    opU.preimage (FiberBundle.continuous_proj _ _)
  have mem : W p ∈ (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle IX _)) := hmem
  have hT : ContMDiffAt TX TP ∞ T (W p) :=
    (h.contMDiffOn_tangentMapWithin (by simp) opU.uniqueMDiffOn).contMDiffAt
      (op.mem_nhds mem)
  have hsecond : ContMDiff TP IP ∞ (fun v : TangentBundle IP (S.model × V) => v.2) :=
    contMDiff_snd_tangentBundle_modelSpace (S.model × V) IP
  apply (hsecond.contMDiffAt.comp p (hT.comp p hw)).congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually_mem (op.mem_nhds mem)] with t ht
  change mfderiv IX IP P.point (f t) (w t) = mfderivWithin IX IP P.point U (f t) (w t)
  rw [mfderivWithin_of_mem_nhds (opU.mem_nhds ht)]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.BettiPatch
