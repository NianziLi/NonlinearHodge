import NonlinearBKNMorphism.Geometry.Linearization.LineFrames
import NonlinearBKNMorphism.Geometry.Linearization.SmoothJet

/-!
# A smooth intrinsic fiber connection for the obstruction example

The coordinate formula defines both covariant derivatives on actual
vertical sections. Smoothness and the two scalar bracket identities
are checked for all locally smooth fields.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

open Complex NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved
open scoped ComplexConjugate

namespace NonlinearBKNMorphism.Graphs.Line.Obstruction

set_option maxHeartbeats 600000

abbrev TangentField := ((x : Plane) → bundle.T10 x)
abbrev AntiField := ((x : Plane) → bundle.T01 x)

def component (U : TangentField) (x : Plane) := lineFrame x (U x)
def antiComponent (Z : AntiField) (x : Plane) := antiFrame x (Z x)

theorem component_smooth {U : TangentField} {x : Plane}
    (hu : SmoothComplexAt ℂ ℂ (fun y => (U y).val) x) :
    ContDiffAt ℝ ∞ (component U) x :=
  ((smooth_tangent_iff _ _).mp hu.1).snd

theorem antiComponent_smooth {Z : AntiField} {x : Plane}
    (hz : SmoothComplexAt ℂ ℂ (fun y => (Z y).val) x) :
    ContDiffAt ℝ ∞ (antiComponent Z) x :=
  conjCLE.contDiff.contDiffAt.comp x ((smooth_tangent_iff _ _).mp hz.1).snd

theorem generator_smooth {f : Plane → ℂ} {x : Plane} (hf : ContDiffAt ℝ ∞ f x) :
    SmoothComplexAt ℂ ℂ (fun y => (generator y (f y)).val) x :=
  ⟨(smooth_tangent_iff _ _).mpr (contDiffAt_const.prodMk hf),
    (smooth_tangent_iff _ _).mpr
      (contDiffAt_const.prodMk ((contDiffAt_const (c := I)).mul hf).neg)⟩

theorem dz_smooth {g : Plane → ℂ} {x : Plane} (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (dz g) x := by
  have h := hg.fderiv_right (m := ∞) (by simp)
  unfold dz
  simp only [div_eq_mul_inv]
  exact ((h.clm_apply (contDiffAt_const (c := ((0,1) : Plane)))).sub
    ((contDiffAt_const (c := I)).mul (h.clm_apply (contDiffAt_const (c := ((0,I) : Plane))))))
    |>.mul contDiffAt_const

def cov (x : Plane) (U : TangentField) : bundle.T10 x →ₗ[ℂ] bundle.T10 x :=
  (lineFrame x).symm.toLinearMap.comp
    ((dz (component U) x + conj x.2 * component U x) • (lineFrame x).toLinearMap)

def covBar (x : Plane) (U : TangentField) : bundle.T01 x →ₗ[ℂ] bundle.T10 x :=
  (lineFrame x).symm.toLinearMap.comp
    (dzBar (component U) x • (antiFrame x).toLinearMap)

private theorem action (x : Plane) (w : bundle.T10 x) (g : Plane → ℂ) :
    tangentAction ℂ ℂ x w.val g = lineFrame x w * dz g x :=
  (congrArg (fun a : V10 x => tangentAction ℂ ℂ x a.val g)
    (generator_scalar x w).symm).trans (tangent_action _ _ _)

private theorem act (U : TangentField) (g : Plane → ℂ) :
    fieldAction ℂ ℂ (fun y => (U y).val) g = component U * dz g :=
  funext fun x => action x _ g

private theorem actBar (Z : AntiField) (g : Plane → ℂ) :
    fieldAction ℂ ℂ (fun y => (Z y).val) g = antiComponent Z * dzBar g :=
  funext fun x => anti_action x _ g

def lineConnection : FiberConnection bundle where
  cov := cov
  covBar := covBar
  torsion x Z U hz hu g hg := by
    have hf := (component_smooth hu).differentiableAt (by simp)
    have hk := (component_smooth hz).differentiableAt (by simp)
    have hd := dz_diff (contMDiffAt_iff_contDiffAt.mp hg)
    rw [action,action,action,act,act,map_sub,dz_leibniz hf hd,dz_leibniz hk hd]
    change ((dz (component U) x + conj x.2 * component U x) * component Z x -
      (dz (component Z) x + conj x.2 * component Z x) * component U x) * dz g x =
      component Z x * _ - component U x * _
    ring
  dolbeault x Z U hz hu := by
    refine ⟨antiGenerator x (-(component U x * dz (antiComponent Z) x)),?_⟩
    intro g hg
    have hf := (component_smooth hu).differentiableAt (by simp)
    have hk := (antiComponent_smooth hz).differentiableAt (by simp)
    have d := contMDiffAt_iff_contDiffAt.mp hg
    rw [action,anti_action,anti_action,action,act,actBar,dzBar_leibniz hf (dz_diff d),
      dz_leibniz hk (dzBar_diff d),commute_mixed d]
    have e (a : ℂ) : antiFrame x (antiGenerator x a) = a := (antiFrame x).apply_symm_apply a
    rw [e]
    change (dzBar (component U) x * antiComponent Z x) * dz g x + _ =
      antiComponent Z x * _ - component U x * _
    ring

theorem line_regular : lineConnection.Regular := by
  intro x U Z hu hz
  have hf := component_smooth hu
  exact generator_smooth (((dz_smooth hf).add
    ((conjCLE.contDiff.contDiffAt.comp x contDiffAt_snd).mul hf)).mul (component_smooth hz))

theorem coordinate_cov (x : Plane) (U : TangentField) (a : ℂ) :
    lineFrame x (lineConnection.cov x U (generator x a)) =
      a * dz (component U) x + symbol x a (component U x) := by
  change (dz (component U) x + conj x.2 * component U x) * a = _
  rw [symbol_apply]
  ring

theorem coordinate_covBar (x : Plane) (U : TangentField) (a : ℂ) :
    lineFrame x (lineConnection.covBar x U (antiGenerator x a)) =
      a * dzBar (component U) x := by
  change dzBar (component U) x * antiFrame x ((antiFrame x).symm a) = _
  rw [LinearEquiv.apply_symm_apply,mul_comm]

end NonlinearBKNMorphism.Graphs.Line.Obstruction
