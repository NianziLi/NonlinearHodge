import NonlinearBKNMorphism.Geometry.Correspondence.PresentationAlpha
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixPluriharmonic
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyExistence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryFiberSimpson

/-!
# Infinitesimal action in the analytic presentation

The real fundamental field differentiates the inverse orbit, agreeing
with the signed infinitesimal action in the harmonic metric construction.
The coefficient of the connection in the flat frame therefore acts by
the negative of the self-adjoint coefficient of the reduction.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open ComplexFiberBundle.Geometry.HarmonicMetrics
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Orbit

variable (M N : ComplexManifold.{0}) [Group M.carrier] [MulAction M.carrier N.carrier]

local notation "IM" => 𝓘(ℂ,M.model)
local notation "IN" => 𝓘(ℂ,N.model)

/-- Differentiate a constant orbit expression. This also fixes the
sign without needing an independent formula for inversion. -/
private theorem stationary
    (ha : MDifferentiable (ModelWithCorners.prod IM IN) IN
      (fun z : M.carrier × N.carrier => z.1 • z.2))
    {W Q : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace Q]
    [ChartedSpace W Q] {x : Q} {r : Q → M.carrier} {u : Q → N.carrier}
    (hr : MDifferentiableAt 𝓘(ℂ,W) IM r x) (hu : MDifferentiableAt 𝓘(ℂ,W) IN u x)
    (y : N.carrier) (h₁ : r x = 1) (h₂ : u x = y) (he : ∀ q, r q • u q = y) (v : W) :
    mfderiv 𝓘(ℂ,W) IN u x v = actionField M N (mfderiv 𝓘(ℂ,W) IM r x v) y := by
  let f := fun z : M.carrier × N.carrier => z.1 • z.2
  let g := fun q => (r q,u q)
  let a : M.model := mfderiv 𝓘(ℂ,W) IM r x v
  let b : N.model := mfderiv 𝓘(ℂ,W) IN u x v
  let D : M.model × N.model →L[ℂ] N.model :=
    mfderiv (ModelWithCorners.prod IM IN) IN f (1,y)
  have hf : f ∘ g = (fun _ => y) := funext he
  have hd := mfderiv_comp_of_eq (ha (1,y)) (hr.prodMk hu) (Prod.ext h₁ h₂)
  change mfderiv 𝓘(ℂ,W) IN (f ∘ g) x = _ at hd
  rw [hf,mfderiv_const,mfderiv_prodMk hr hu] at hd
  let df (z : M.carrier × N.carrier) : M.model × N.model →L[ℂ] N.model :=
    mfderiv (ModelWithCorners.prod IM IN) IN f z
  have hz : df (r x,u x) (a,b) = 0 := DFunLike.congr_fun hd.symm v
  rw [h₁,h₂] at hz
  have hb : D (a,b) = mfderiv IM IN (fun k : M.carrier => k • y) 1 a +
      mfderiv IN IN (fun z : N.carrier => (1 : M.carrier) • z) y b :=
    mfderiv_prod_eq_add_apply (v := (a,b)) (ha (1,y))
  rw [show (fun z : N.carrier => (1 : M.carrier) • z) = id from funext (one_smul M.carrier),
    mfderiv_id] at hb
  let c : N.model := mfderiv IM IN (fun k : M.carrier => k • y) 1 a
  have hm : c + b = 0 := hb.symm.trans hz
  have hs := AssociatedHiggs.localAction_fundamental_identification M N ha y a
  exact (eq_neg_of_add_eq_zero_right hm).trans (congrArg Neg.neg hs.symm)

end Orbit

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)



open NzLean.NonlinearHarmonicMetrics Definition515
variable (p : L.G.AnalyticPresentation)

local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => ComplexManifold.model (ReductiveGroup.AnalyticPresentation.G p)
local notation "H" => ComplexManifold.carrier (ReductiveGroup.AnalyticPresentation.G p)


open NzLean.Algebra.RealFormDifferentialExtension (differential)
open ComplexFiberBundle.Geometry.HarmonicMetrics

local notation "K₀" => presentedGroup m p


/-- Evaluation at a fixed point in the analytic presentation. -/
def fieldMap (y : Y) : A →L[ℂ] V := by
  let _ := L.analyticAction p
  let T : A →ₗ[ℂ] V := (LinearMap.proj y).comp (actionField p.G L.Y)
  exact T.toContinuousLinearMap

theorem fieldMap_apply (y : Y) (a : A) :
    let _ := L.analyticAction p
    fieldMap p y a = actionField p.G L.Y a y := rfl

open private real_eq_complex from NonlinearBKNMorphism.Geometry.Correspondence.PresentationSmooth

theorem fundamental_actionField (y : Y) (a : E) :
    let _ := L.analyticAction p
    fundamental G E V y a = actionField p.G L.Y (p.differential a) y := by
  let _ := L.analyticAction p
  let _ := MatrixModel.complexLie.{0} L.G
  let _ := MatrixModel.realLie.{0} L.G
  let _ := smoothGroupAction L (MatrixModel.coordinates.{0} L.G)
  let u := fun k : G => k⁻¹ • y
  have hu : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,V) u 1 :=
    inverseOrbitHol L (MatrixModel.coordinates.{0} L.G) y 1
  have hr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) u 1 :=
    (smooth_inverse_orbit (K := G) (L := E) («E» := V) y).mdifferentiable (by simp) 1
  have h₀ : u 1 = y := by simp [u]
  have he (k : G) : p.e k • u k = y := by
    change p.e.symm (p.e k) • ((k : G)⁻¹ • y) = y
    rw [p.e.symm_apply_apply,smul_inv_smul]
  have ha := mdifferentiable_action p.G L.Y (L.analyticHolomorphic p)
  exact (real_eq_complex hu hr a).trans
    (stationary p.G L.Y ha (p.forward_holomorphic 1) hu y (map_one _) h₀ he a)

theorem coefficient_localAlpha
    (U : Submodule ℝ A) [ChartedSpace U K₀] [LieGroup 𝓘(ℝ,U) ∞ K₀]
    (hi : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,A) ∞ (m.presentedGroup p).subtype)
    (hsplit : Function.Bijective (fun z : U × U =>
      differential U A (m.presentedGroup p).subtype z.1 +
      Complex.I • differential U A (m.presentedGroup p).subtype z.2))
    {g : B → H} {t : B} (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,A) g t) (v : B) :
    p.differential (m.coefficient (p.e.symm ∘ g) t v) =
      -localAlpha p.G K₀ U hsplit g t v := by
  rw [coefficient_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,
    m.dualForm_localAlpha p (m.presented_compact p) U hi hsplit hg v,smul_smul]
  norm_num

theorem coefficient_actionField
    (U : Submodule ℝ A) [ChartedSpace U K₀] [LieGroup 𝓘(ℝ,U) ∞ K₀]
    (hi : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,A) ∞ (m.presentedGroup p).subtype)
    (hsplit : Function.Bijective (fun z : U × U =>
      differential U A (m.presentedGroup p).subtype z.1 +
      Complex.I • differential U A (m.presentedGroup p).subtype z.2))
    {g : B → H} {t : B} (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,A) g t) (y : Y) (v : B) :
    let _ := L.analyticAction p
    fundamental G E V y (m.coefficient (p.e.symm ∘ g) t v) =
      -actionField p.G L.Y (localAlpha p.G K₀ U hsplit g t v) y := by
  let _ := L.analyticAction p
  rw [fundamental_actionField p,m.coefficient_localAlpha p U hi hsplit hg v,map_neg]
  rfl

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
