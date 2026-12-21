import NonlinearBKNMorphism.Geometry.Subbundles.DualLocal

/-!
# The connection on the hyperplane line bundle

The scalar projection in a fixed line frame gives a smooth connection
on the actual vector atlas of O(1). The overlap rule is obtained in
coordinates from the varying change of representative.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance connectionDualBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance connectionDualRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local notation "X₀" => B × Model m
local notation "δ" => Coupling.Global.D

set_option maxHeartbeats 650000



private theorem inverse_deriv (s : D.Space) {z : X₀} (hz : z ∈ (chartAt X₀ s).target) :
    let c := chartAt X₀ s
    fderiv ℝ (chartAt X₀ (c.symm z) ∘ c.symm) z = δ X₀ X₀ c.symm z := by
  let c := chartAt X₀ s
  let d := chartAt X₀ (c.symm z)
  have dc : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have dd : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ d (c.symm z) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds (mem_chart_source _ _))
  have e : δ X₀ X₀ d (c.symm z) = ContinuousLinearMap.id ℝ X₀ :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,X₀)) (x := c.symm z)
  have h := mfderiv_comp z (dd.mdifferentiableAt (by simp)) (dc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact h.trans ((congrArg (fun M : X₀ →L[ℝ] X₀ => M.comp (δ X₀ X₀ c.symm z)) e).trans rfl)

theorem chart_inverse_deriv (s : D.Space) :
    let c := chartAt X₀ s
    δ X₀ X₀ c.symm (c s) = ContinuousLinearMap.id ℝ X₀ := by
  let c := chartAt X₀ s
  have h := mem_chart_source X₀ s
  have ht : c s ∈ c.target := c.map_source h
  have he : c ∘ c.symm =ᶠ[𝓝 (c s)] id := by
    filter_upwards [c.open_target.eventually_mem ht] with z hz
    exact c.right_inv hz
  have hh : fderiv ℝ (chartAt X₀ (c.symm (c s)) ∘ c.symm) (c s) = δ X₀ X₀ c.symm (c s) :=
    D.inverse_deriv s ht
  rw [c.left_inv h] at hh
  exact hh.symm.trans ((he.fderiv_eq (𝕜 := ℝ)).trans fderiv_id)

variable (L : D.frames.Connection) {a b s : D.Space}

theorem dual_inBase {z : X₀} (hz : z ∈ (chartAt X₀ s).target)
    (ha : (chartAt X₀ s).symm z ∈ D.inFrame a) :
    inBase (D.dualCoeff L) a s z =
      dualAction (D.tautologicalForm L a (chartAt X₀ s).symm z) := by
  have hp : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ (chartAt X₀ s).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt X₀ s).open_target.mem_nhds hz)
  dsimp only [inBase]
  rw [D.inverse_deriv s hz]
  exact D.dualCoeff_pull L ha hp

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem dual_near (ha : s ∈ D.inFrame a) :
    let c := chartAt X₀ s
    ∀ᶠ z in 𝓝 (c s), z ∈ c.target ∧ c.symm z ∈ D.inFrame a := by
  let c := chartAt X₀ s
  have ht : c s ∈ c.target := c.map_source (mem_chart_source _ _)
  have hm : c.symm (c s) ∈ D.inFrame a := by rw [c.left_inv (mem_chart_source _ _)];exact ha
  exact (c.open_target.eventually_mem ht).and ((c.continuousAt_symm ht).eventually
    ((chartAt X₀ a).open_source.eventually_mem hm))

theorem dual_inBase_smooth (ha : s ∈ D.inFrame a) :
    ContDiffAt ℝ ∞ (inBase (D.dualCoeff L) a s) (chartAt X₀ s s) := by
  let c := chartAt X₀ s
  have h := D.dual_near ha
  have hc : ∀ᶠ z in 𝓝 (c s), ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ c.symm z :=
    h.mono fun _ hz => contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.1)
  have hs := D.tautologicalForm_smooth L h.self_of_nhds.2 hc
  apply (dualAction.contDiff.contDiffAt.comp (c s) hs).congr_of_eventuallyEq
  exact h.mono fun _ hz => D.dual_inBase L hz.1 hz.2

theorem dual_inBase_gauge (ha : s ∈ D.inFrame a) (hb : s ∈ D.inFrame b) (v : X₀) :
    ∀ᶠ z in 𝓝 (chartAt X₀ s s),
      (inBase (D.dualCoeff L) b s z v).comp (D.dualBundle.transition a b s z) =
        (D.dualBundle.transition a b s z).comp (inBase (D.dualCoeff L) a s z v) -
          fderiv ℝ (D.dualBundle.transition a b s) z v := by
  let c := chartAt X₀ s
  let g := D.scale b a ∘ c.symm
  filter_upwards [D.dual_near ha,D.dual_near hb] with z za zb
  have hp : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds za.1)
  have hg : DifferentiableAt ℝ g z :=
    ((D.scale_smooth zb.2 za.2).comp z hp).contDiffAt.differentiableAt (by simp)
  have h : fderiv ℝ (D.dualBundle.transition a b s) z = scalarEnd.comp (fderiv ℝ g z) :=
    (scalarEnd.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  have hu := D.tautologicalForm_change L za.2 zb.2 hp v
  rw [D.dual_inBase L zb.1 zb.2,D.dual_inBase L za.1 za.2,h]
  apply ContinuousLinearMap.ext
  intro w
  rw [ContinuousLinearMap.comp_apply,dualAction_apply,sub_apply,ContinuousLinearMap.comp_apply,
    dualAction_apply]
  change -(D.tautologicalForm L b c.symm z ![v] * (g z * w)) =
    g z * -(D.tautologicalForm L a c.symm z ![v] * w) - fderiv ℝ g z v * w
  rw [← mul_assoc, hu]
  ring

/-- Connection on the bundle of linear functionals on the tautological lines. -/
def dualConnection : D.dualBundle.Connection where
  form := D.dualCoeff L
  smooth _ _ ha := D.dual_inBase_smooth L ha
  gauge _ _ _ ha hb := D.dual_inBase_gauge L ha hb

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
