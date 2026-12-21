import NonlinearBKNMorphism.Geometry.Subbundles.DualConnection

/-!
# First Chern form of the hyperplane bundle

The connection defined on O(1) by duality and orthogonal projection
has precisely the curvature representative used for the section and
subbundle degrees. We use the real normalization i/(2π).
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
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance chernDualBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance chernDualRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance chernDualT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance chernDualSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


local notation "X₀" => B × Model m
local notation "δ" => Coupling.Global.D

set_option maxHeartbeats 650000


section Scalar

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem scalar_trace (a : ℂ) :
    LinearMap.trace ℂ ℂ (scalarEnd a).toLinearMap = a := by
  have he : (scalarEnd a).toLinearMap = a • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := rfl
  rw [he,map_smul,LinearMap.trace_id,Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one]

private theorem action_curvature {A : Y → Y [⋀^Fin 1]→L[ℝ] ℂ} {x : Y}
    (h : DifferentiableAt ℝ A x) (v w : Y) :
    Subbundles.Projective537.curvature (dualAction ∘ A) x v w = scalarEnd (-extDeriv A x ![v,w]) := by
  have hd : fderiv ℝ (dualAction ∘ A) x = dualAction.comp (fderiv ℝ A x) :=
    ((ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Y [⋀^Fin 1]→L[ℝ] ℂ)
      (F := Y →L[ℝ] ℂ →L[ℂ] ℂ) (dualAction (Y := Y))).comp x h.hasFDerivAt).fderiv
  have h₁ : (0 : Fin 2).removeNth ![v,w] = ![w] := by funext i;fin_cases i;rfl
  have h₂ : (1 : Fin 2).removeNth ![v,w] = ![v] := by funext i;fin_cases i;rfl
  apply ContinuousLinearMap.ext
  intro z
  change Subbundles.Projective537.curvature (dualAction ∘ A) x v w z = -extDeriv A x ![v,w] * z
  unfold Subbundles.Projective537.curvature extDeriv
  rw [hd,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,h₁,h₂]
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,sub_apply,add_apply,
    dualAction_apply,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  change -((fderiv ℝ A x v) ![w] * z) - -((fderiv ℝ A x w) ![v] * z) +
    -((A x) ![v] * -((A x) ![w] * z)) - -((A x) ![w] * -((A x) ![v] * z)) =
      -((fderiv ℝ A x v) ![w] + -((fderiv ℝ A x w) ![v])) * z
  ring

private theorem action_chern {A : Y → Y [⋀^Fin 1]→L[ℝ] ℂ} {x : Y}
    (h : DifferentiableAt ℝ A x) (v w : Y) :
    firstChern (dualAction ∘ A) x v w = -Subbundles.chernForm A x v w := by
  rw [firstChern, action_curvature h, scalar_trace, Subbundles.chernForm,Complex.neg_im]
  ring

private theorem recenter {H : Gauge Y ℂ} {x : Y} (h : DifferentiableAt ℝ H x) (v w : Y) :
    firstChern (fun z => H (x + z)) 0 v w = firstChern H x v w := by
  have ha : HasFDerivAt H (fderiv ℝ H x) (x + 0) := by rw [add_zero];exact h.hasFDerivAt
  have hb : HasFDerivAt (fun z => H (x + z)) (fderiv ℝ H x) 0 :=
    ha.comp 0 ((hasFDerivAt_id (0 : Y)).const_add x)
  simp only [firstChern,Subbundles.Projective537.curvature,hb.fderiv,add_zero]

end Scalar

variable (L : D.frames.Connection)

/-- The first Chern form of the actual dual connection is the form
entering the degree of a projective subbundle. -/
theorem dual_chernForm (s : D.Space) (v w : X₀) :
    (D.dualConnection L).chernForm s v w =
      (show X₀ [⋀^Fin 2]→L[ℝ] ℝ from D.dualForm L s) ![v,w] := by
  let c := chartAt X₀ s
  let H := inBase (D.dualCoeff L) s s
  let A := D.tautologicalForm L s c.symm
  have hs : s ∈ D.inFrame s := mem_chart_source _ _
  have h := D.dual_near hs
  have hc : ∀ᶠ z in 𝓝 (c s), ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ c.symm z :=
    h.mono fun _ hz => contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.1)
  have hH : DifferentiableAt ℝ H (c s) := (D.dual_inBase_smooth L hs).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A (c s) :=
    (D.tautologicalForm_smooth L h.self_of_nhds.2 hc).differentiableAt (by simp)
  have he : H =ᶠ[𝓝 (c s)] dualAction ∘ A := h.mono fun _ hz => D.dual_inBase L hz.1 hz.2
  change firstChern (fun z => H (c s + z)) 0 v w = _
  rw [recenter hH]
  have eq : firstChern H (c s) v w = firstChern (dualAction ∘ A) (c s) v w := by
    unfold firstChern Subbundles.Projective537.curvature
    rw [he.eq_of_nhds,he.fderiv_eq]
  rw [eq,action_chern hA]
  have hh : (show X₀ [⋀^Fin 2]→L[ℝ] ℝ from D.dualForm L (c.symm (c s)))
      ![δ X₀ X₀ c.symm (c s) v,δ X₀ X₀ c.symm (c s) w] =
      -Subbundles.chernForm A (c s) v w := D.dualForm_plot L h.self_of_nhds.2 hc v w
  have hi : δ X₀ X₀ c.symm (c s) = ContinuousLinearMap.id ℝ X₀ := D.chart_inverse_deriv s
  rw [hi,c.left_inv hs] at hh
  exact hh.symm

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
