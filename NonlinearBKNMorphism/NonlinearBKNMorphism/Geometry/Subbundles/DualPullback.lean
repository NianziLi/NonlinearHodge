import NonlinearBKNMorphism.Geometry.Subbundles.TautologicalPlot
import NonlinearBKNMorphism.Geometry.Subbundles.DualFrames
import NonlinearBKNMorphism.Geometry.Subbundles.AffineCurvature

/-!
# Curvature of the dual tautological line on a real plot

The projective curvature, originally evaluated in the preferred frame
at each point, is the exterior derivative of the projected scalar
connection in any fixed chart. The change of unitary frame is allowed
to vary along the plot.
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

local instance frameBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance frameRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance frameT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance frameSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


local notation "X₀" => B × Model m
local notation "δ" => Coupling.Global.D

set_option maxHeartbeats 650000


open private NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective.AffineLines.eval_eq
  from NonlinearBKNMorphism.Geometry.Subbundles.AffineCurvature

variable (L : D.frames.Connection)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Y → D.Space} {x : Y} {a : D.Space}

def tautologicalForm (a : D.Space) (p : Y → D.Space) :=
  L.onPlotLine (D.frameIndex a) (D.proj ∘ p) (D.lineFrame a ∘ p)

omit [T2Space S] [SecondCountableTopology S] in
theorem tautologicalForm_smooth (ha : p x ∈ D.inFrame a)
    (hp : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,X₀) ∞ p t) :
    ContDiffAt ℝ ∞ (D.tautologicalForm L a p) x :=
  L.onPlotLine_smooth (u := D.proj ∘ p) (r := D.lineFrame a ∘ p) (D.frame_mem ha)
    (hp.mono fun t ht => (D.smooth_proj _).comp t ht)
    (((D.frame_smooth ha).comp x hp.self_of_nhds).contDiffAt) (D.frame_nonzero a _)

/-- Evaluation in any fixed local frame. -/
theorem dualForm_plot (ha : p x ∈ D.inFrame a)
    (hp : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,X₀) ∞ p t) (v w : Y) :
    (show X₀ [⋀^Fin 2]→L[ℝ] ℝ from D.dualForm L (p x))
        ![δ Y X₀ p x v,δ Y X₀ p x w] =
      -Subbundles.chernForm (D.tautologicalForm L a p) x v w := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  let u := D.proj ∘ p
  let j := D.frameIndex (p x)
  let l := D.translate a j
  have hj : D.proj (p x) ∈ D.frames.baseSet j := D.frames.mem_baseSet_at _
  have hl : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ l (p x) := D.translate_smooth ha hj
  have hu : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u t :=
    hp.mono fun t ht => (D.smooth_proj _).comp t ht
  have hm : ∀ᶠ y in 𝓝 (p x), y ∈ D.inFrame a ∧ D.proj y ∈ D.frames.baseSet j :=
    ((chartAt X₀ a).open_source.eventually_mem ha).and
      (D.continuous_proj.continuousAt.eventually ((D.frames.isOpen_baseSet j).eventually_mem hj))
  have h₀ := hp.self_of_nhds
  have ev := D.affine.eval_eq L.gaugeAt (p x) l hl
    (hm.mono fun _ ht => D.translate_reads ht.1 ht.2) (L.diff _)
    (δ Y X₀ p x v) (δ Y X₀ p x w)
  have hne : (l ∘ p) x ≠ 0 := (D.translate_reads ha hj).choose
  have hv (z : Y) : (δ X₀ B D.proj (p x) (δ Y X₀ p x z),δ X₀ E l (p x) (δ Y X₀ p x z)) =
      (δ Y B u x z, fderiv ℝ (l ∘ p) x z) := by
    have h₁ := mfderiv_comp x ((D.smooth_proj (p x)).mdifferentiableAt (by simp))
      (h₀.mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp x (hl.mdifferentiableAt (by simp)) (h₀.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h₂
    exact Prod.ext (DFunLike.congr_fun h₁.symm z) (DFunLike.congr_fun h₂.symm z)
  have hform : L.onPlotLine j u (l ∘ p) =ᶠ[𝓝 x] D.tautologicalForm L a p := by
    filter_upwards [hp,h₀.continuousAt.eventually hm,hu] with t ht hty hut
    exact L.onPlotLine_change D.unitary (i := D.frameIndex a) (j := j) (r := D.lineFrame a ∘ p)
      (D.frame_mem hty.1) hty.2 hut
      (((D.frame_smooth hty.1).comp t ht).contDiffAt.differentiableAt (by simp))
  refine ev.trans ?_
  change Subbundles.chernForm ((-1 : ℝ) • coefficient (L.centered j (u x))) (0,(l ∘ p) x)
    (δ X₀ B D.proj (p x) (δ Y X₀ p x v),δ X₀ E l (p x) (δ Y X₀ p x v))
    (δ X₀ B D.proj (p x) (δ Y X₀ p x w),δ X₀ E l (p x) (δ Y X₀ p x w)) = _
  rw [hv,hv,L.plot_curvature (x := x) (u := u) (r := l ∘ p) hj hu ((hl.comp x h₀).contDiffAt) hne]
  unfold Subbundles.chernForm
  rw [hform.extDeriv_eq]

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
