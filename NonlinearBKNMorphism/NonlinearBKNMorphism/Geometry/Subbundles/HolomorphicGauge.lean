import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveLiftRay
import NonlinearBKNMorphism.Geometry.Subfibrations.JointCover

/-!
# Vector bundle gauges and local holomorphic frames

A holomorphic frame for the given connection has vanishing (0,1)
connection form. In the original unitary coordinates this says that
dg − gA is complex linear. We normalize g at the center of the chart.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations Subbundles.Projective537
open Graphs.ComplexCoordinates Sections

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance gaugePointBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance gaugePointRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000



open private pair_realD from
  NonlinearBKNMorphism.Geometry.Subfibrations.JointCover

local notation "EndE" => E →L[ℂ] E

def GaugeComplex (L : D.frames.Connection) (i : ι) (g : S → EndE) (s : S) : Prop :=
  ∀ v : B, ∀ z : E,
    δ B EndE g s (Complex.I • v) z - g s (L.form i s (Complex.I • v) z) =
      Complex.I • (δ B EndE g s v z - g s (L.form i s v z))

def HolomorphicFrames (L : D.frames.Connection) : Prop :=
  ∀ s : S, ∃ g : S → EndE, g s = ContinuousLinearMap.id ℂ E ∧
    ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g t ∧
      D.GaugeComplex L (D.frames.indexAt s) g t

variable {a x : D.Space} {g : S → E →L[ℂ] E}

def gaugeVector (a : D.Space) (g : S → EndE) (x : D.Space) :=
  g (D.proj x) (D.lineFrame a x)

def gaugeRatio (a : D.Space) (g : S → EndE) :=
  ratioCoord (D.preferred a) ∘ D.gaugeVector a g

theorem gaugeVector_smooth (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x)) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (D.gaugeVector a g) x :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.contDiffAt.contMDiffAt.comp x
    (hg.comp x (D.smooth_proj x))).clm_apply (D.frame_smooth hx)

theorem gaugeVector_deriv (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x)) (v : X₀) :
    δ X₀ E (D.gaugeVector a g) x v =
      g (D.proj x) (δ X₀ E (D.lineFrame a) x v) + δ B EndE g (D.proj x) v.1 (D.lineFrame a x) := by
  let P := (EndE) × E
  let f := fun u : P => u.1 u.2
  let j := fun y => ((g ∘ D.proj) y,D.lineFrame a y)
  let R := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp (ContinuousLinearMap.fst ℝ EndE E)
  let T := ContinuousLinearMap.snd ℝ EndE E
  have df := (R.hasFDerivAt (x := j x)).clm_apply T.hasFDerivAt
  have hf : DifferentiableAt ℝ f (j x) := df.differentiableAt
  have h := hg.comp x (D.smooth_proj x)
  have hr := D.frame_smooth hx
  have hj : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,P) ∞ j x := h.prodMk_space hr
  change realD X₀ E (f ∘ j) x v = _
  rw [realD_comp x hf.mdifferentiableAt (hj.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,realD_model]
  have hu : realD X₀ P j x v =
      (realD X₀ EndE (g ∘ D.proj) x v,realD X₀ E (D.lineFrame a) x v) :=
    pair_realD h hr v
  rw [hu,realD_comp x (hg.mdifferentiableAt (by simp))
    ((D.smooth_proj x).mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply,D.base_deriv]
  have hd : fderiv ℝ f (j x) = _ := df.fderiv
  rw [hd]
  rfl

theorem gaugeRatio_smooth (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x))
    (hn : index (D.preferred a) (D.gaugeVector a g x) ≠ 0) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,W₀) ∞ (D.gaugeRatio a g) x :=
  ((ratio_smooth _ _ hn).restrict_scalars ℝ).contMDiffAt.comp x (D.gaugeVector_smooth hx hg)

theorem gaugeRatio_deriv (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x))
    (hn : index (D.preferred a) (D.gaugeVector a g x) ≠ 0) (v : X₀) :
    realD X₀ W₀ (D.gaugeRatio a g) x v = fderiv ℝ (ratioCoord (D.preferred a))
      (D.gaugeVector a g x) (δ X₀ E (D.gaugeVector a g) x v) := by
  have hr := ((ratio_smooth _ _ hn).restrict_scalars ℝ).differentiableAt (by simp)
  exact DFunLike.congr_fun ((realD_comp x hr.mdifferentiableAt
    ((D.gaugeVector_smooth hx hg).mdifferentiableAt (by simp))).trans
      (congrArg (fun T : E →L[ℝ] W₀ => T.comp (δ X₀ E (D.gaugeVector a g) x))
        (realD_model _ _))) v

theorem lineFrame_deriv (hx : x ∈ D.inFrame a) (v : X₀) :
    realD X₀ E (D.lineFrame a) x v =
      D.preferred a (direction (realD X₀ W₀ (D.coordinate (D.frameIndex a) (D.preferred a)) x v)) := by
  have hr := (AffineLines.realize_smooth (D.preferred a)).restrict_scalars ℝ
  have hc := D.smooth_coord _ _ (D.frame_mem hx) (D.frame_ray hx)
  unfold lineFrame
  rw [realD_comp x (hr.contDiffAt.differentiableAt (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    realD_model,AffineLines.realize_deriv]

omit [IsManifold 𝓘(ℂ,B) 1 S] [FiniteDimensional ℂ B] in
theorem frame_index_one (a x : D.Space) :
    index (D.preferred a) (D.lineFrame a x) = 1 :=
  index_realize _ _

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
