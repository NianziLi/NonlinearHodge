import NonlinearBKNMorphism.Geometry.Subbundles.DualPullback
import NonlinearBKNMorphism.Geometry.Subbundles.TautologicalScale

/-!
# Projected and dual connection forms

Orthogonal projection determines the connection of the tautological
line in the normalized frame. The negative scalar coefficient defines
the dual connection, with the gauge law for the inverse cocycle.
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

local instance localDualBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance localDualRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local notation "X₀" => B × Model m
local notation "δ" => Coupling.Global.D

set_option maxHeartbeats 650000


variable (L : D.frames.Connection)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Y → D.Space} {x : Y} {a b : D.Space}

/-- Change of the scalar connection under the actual tautological cocycle. -/
theorem tautologicalForm_change (ha : p x ∈ D.inFrame a) (hb : p x ∈ D.inFrame b)
    (hp : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,X₀) ∞ p x) (w : Y) :
    let g := D.scale b a ∘ p
    D.tautologicalForm L b p x ![w] * g x =
      g x * D.tautologicalForm L a p x ![w] + fderiv ℝ g x w := by
  let u := D.proj ∘ p
  let g := D.scale b a ∘ p
  let r := D.lineFrame a ∘ p
  let t := D.lineFrame b ∘ p
  let l := D.translate b (D.frameIndex a) ∘ p
  have hu : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u x := (D.smooth_proj _).comp x hp
  have dr : DifferentiableAt ℝ r x :=
    ((D.frame_smooth ha).comp x hp).contDiffAt.differentiableAt (by simp)
  have dt : DifferentiableAt ℝ t x :=
    ((D.frame_smooth hb).comp x hp).contDiffAt.differentiableAt (by simp)
  have dg : DifferentiableAt ℝ g x :=
    ((D.scale_smooth hb ha).comp x hp).contDiffAt.differentiableAt (by simp)
  have h₁ : L.onPlotLine (D.frameIndex a) u l x = D.tautologicalForm L b p x :=
    L.onPlotLine_change D.unitary (u := u) (r := t) (D.frame_mem hb) (D.frame_mem ha) hu dt
  have he : l =ᶠ[𝓝 x] g • r := by
    filter_upwards [hp.continuousAt.eventually ((chartAt X₀ a).open_source.eventually_mem ha),
      hp.continuousAt.eventually ((chartAt X₀ b).open_source.eventually_mem hb)] with y hya hyb
    exact D.translate_eq_smul hyb hya
  have h₂ : L.onPlotLine (D.frameIndex a) u l x = L.onPlotLine (D.frameIndex a) u (g • r) x := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [Connection.onPlotLine_apply, Connection.onPlotLine_apply, he.eq_of_nhds, he.fderiv_eq]
  rw [← h₁,h₂]
  exact L.onPlotLine_smul (r := r) (f := g) (i := D.frameIndex a) (u := u)
    (D.frame_nonzero a _) (D.scale_ne_zero hb ha) dr dg w

/-- Scalar form in a local frame of O(-1). -/
def projectedCoeff (a y : D.Space) : X₀ →L[ℝ] ℂ :=
  let r := D.lineFrame a
  let T := (L.form (D.frameIndex a) (D.proj y)).comp (δ X₀ B D.proj y)
  (‖r y‖ ^ 2)⁻¹ • ((innerSL ℂ (r y)).restrictScalars ℝ).comp
    (δ X₀ E r y + ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp T).flip (r y))

theorem projectedCoeff_pull (ha : p x ∈ D.inFrame a)
    (hp : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,X₀) ∞ p x) (w : Y) :
    D.projectedCoeff L a (p x) (δ Y X₀ p x w) = D.tautologicalForm L a p x ![w] := by
  let r := D.lineFrame a
  have h₁ := mfderiv_comp x ((D.smooth_proj (p x)).mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp x ((D.frame_smooth ha).mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h₂
  have h₃ : δ Y B (D.proj ∘ p) x w = δ X₀ B D.proj (p x) (δ Y X₀ p x w) :=
    DFunLike.congr_fun h₁ w
  have h₄ : fderiv ℝ (r ∘ p) x w = δ X₀ E r (p x) (δ Y X₀ p x w) :=
    DFunLike.congr_fun h₂ w
  symm
  change (‖r (p x)‖ ^ 2)⁻¹ • ⟪r (p x),fderiv ℝ (r ∘ p) x w +
    L.form (D.frameIndex a) (D.proj (p x)) (δ Y B (D.proj ∘ p) x w) (r (p x))⟫_ℂ = _
  rw [h₃,h₄]
  rfl

/-- Negative scalar action of the connection in the dual frame. -/
def dualAction : (Y [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] Y →L[ℝ] ℂ →L[ℂ] ℂ :=
  let toLin := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := Y) (F := ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ Y ℂ (ℂ →L[ℂ] ℂ)) (-scalarEnd)).comp toLin

theorem dualAction_apply (M : Y [⋀^Fin 1]→L[ℝ] ℂ) (w : Y) (z : ℂ) :
    dualAction M w z = -(M ![w] * z) := by
  have he : (fun _ : Fin 1 => w) = ![w] := by funext i; fin_cases i; rfl
  change -(M (fun _ => w) * z) = _
  rw [he]

def dualCoeff (a x : D.Space) : X₀ →L[ℝ] ℂ →L[ℂ] ℂ :=
  (-scalarEnd).comp (D.projectedCoeff L a x)

theorem dualCoeff_pull (ha : p x ∈ D.inFrame a)
    (hp : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,X₀) ∞ p x) :
    (D.dualCoeff L a (p x)).comp (δ Y X₀ p x) = dualAction (D.tautologicalForm L a p x) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro z
  change -(D.projectedCoeff L a (p x) (δ Y X₀ p x w) * z) = _
  rw [D.projectedCoeff_pull L ha hp,dualAction_apply]

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
