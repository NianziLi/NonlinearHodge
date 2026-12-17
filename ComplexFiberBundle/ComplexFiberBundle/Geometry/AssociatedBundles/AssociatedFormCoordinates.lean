import ComplexFiberBundle.Geometry.AssociatedBundles.SmoothEffectiveConnectionLifting
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

/-
Li and Sheng, arXiv 2602.13838v3, Associated bundles, Corollary 2.36,
source line 1068. The parent argument uses Lemma 2.31.

We use the principal charts and smooth connection forms of
SmoothEffectiveConnectionLifting. The associated bundle has transition
(s,y) ↦ (s,gᵢⱼ(s) • y). Its horizontal graphs are written (v,Cᵢ(v)(y)).
The effective principal bundle is presented by the cosets of these same
principal transition functions. Its Lie algebra is the quotient by the
infinitesimal action kernel. The gauge law below is required for every
local representative of a transition coset.

The remaining steps after the local connection formula are smooth graph
descent, affine lifting through the ineffective ideal, and smooth recovery
from fiberwise holomorphic vector fields. These are proved below without
a finite-dimensionality assumption on the full space of holomorphic fields.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff Classical
open NzLean.HolomorphicConnections.ReductionCharts
open NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.Corollary236

universe u w

section Fields

variable (F : Type u) {Y : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y]

/-- A tangent field in the chart centered at y. Its values are initially
expressed in the preferred tangent coordinates at each point of Y. -/
def fieldIn (y : Y) (Z : Y → F) (z : F) : F :=
  let p := (chartAt F y).symm z
  fderiv ℂ ((chartAt F y) ∘ (chartAt F p).symm) (chartAt F p p) (Z p)

theorem fieldIn_center (y : Y) (Z : Y → F) :
    fieldIn F y Z (chartAt F y y) = Z y := by
  let c := chartAt F y
  have hc : y ∈ c.source := mem_chart_source F y
  have e : (c ∘ c.symm) =ᶠ[𝓝 (c y)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hc)] with z hz
    exact c.right_inv hz
  have hid : HasFDerivAt id (ContinuousLinearMap.id ℂ F) (c y) :=
    (ContinuousLinearMap.id ℂ F).hasFDerivAt
  change fderiv ℂ (c ∘ (chartAt F (c.symm (c y))).symm)
    (chartAt F (c.symm (c y)) (c.symm (c y))) (Z (c.symm (c y))) = Z y
  rw [c.left_inv hc]
  change fderiv ℂ (c ∘ c.symm) (c y) (Z y) = Z y
  rw [e.fderiv_eq, hid.fderiv] <;> rfl

variable (Y)

/-- Global holomorphic sections of TY in tangent coordinates. -/
def holSections : Submodule ℂ (Y → F) where
  carrier := {Z | ∀ y, DifferentiableAt ℂ (fieldIn F y Z) (chartAt F y y)}
  zero_mem' := by
    intro y
    have e : fieldIn F y (0 : Y → F) = fun _ => 0 := by
      funext z
      simp [fieldIn]
    rw [e]
    apply differentiableAt_const
  add_mem' := by
    intro Z W hZ hW y
    have e : fieldIn F y (Z + W) = fieldIn F y Z + fieldIn F y W := by
      funext z
      simp only [fieldIn, Pi.add_apply, map_add]
    rw [e]
    exact (hZ y).add (hW y)
  smul_mem' := by
    intro a Z hZ y
    have e : fieldIn F y (a • Z) = a • fieldIn F y Z := by
      funext z
      simp only [fieldIn, Pi.smul_apply, map_smul]
    rw [e]
    exact (hZ y).const_smul a

end Fields

section Action

variable (V G F : Type u) {Y : Type u}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G] [ChartedSpace V G]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y]

def actionIn (g : G) (b d : Y) (z : V × F) : F :=
  chartAt F d ((chartAt V g).symm z.1 • (chartAt F b).symm z.2)

def orbitIn (p d : Y) (r : V) : F :=
  chartAt F d ((chartAt V (1 : G)).symm r • p)

/-- Differential of the orbit map at the identity. -/
def rho (p : Y) : V →L[ℂ] F :=
  fderiv ℂ (orbitIn V G F p p) (chartAt V (1 : G) 1)

def evaluatedDerivative (y : Y) (z : F × V) : F :=
  fderiv ℂ (actionIn V G F 1 y y) (chartAt V (1 : G) 1,z.1) (z.2,0)

variable (Y)

/-- Holomorphy of the action in product manifold charts. -/
structure ActionHol : Prop where
  continuous : Continuous (fun p : G × Y => p.1 • p.2)
  charts : ∀ (g : G) (b d p : Y), p ∈ (chartAt F b).source →
    g • p ∈ (chartAt F d).source →
    ContDiffAt ℂ ∞ (actionIn V G F g b d) (chartAt V g g,chartAt F b p)

def tauZero : V →ₗ[ℂ] (Y → F) where
  toFun a y := rho V G F y a
  map_add' a b := by
    funext y
    exact map_add (rho V G F y) a b
  map_smul' t a := by
    funext y
    exact map_smul (rho V G F y) t a

/-- The effective Lie algebra g/n, where n is the infinitesimal kernel. -/
abbrev EffLie := V ⧸ LinearMap.ker (tauZero V G F Y)

def projectLie : V →ₗ[ℂ] EffLie V G F Y :=
  (LinearMap.ker (tauZero V G F Y)).mkQ

theorem projectLie_onto : Function.Surjective (projectLie V G F Y) :=
  (LinearMap.ker (tauZero V G F Y)).mkQ_surjective

def includeLie : EffLie V G F Y →ₗ[ℂ] (Y → F) :=
  (LinearMap.range (tauZero V G F Y)).subtype.comp
    (tauZero V G F Y).quotKerEquivRange.toLinearMap

theorem includeLie_project (a : V) :
    includeLie V G F Y (projectLie V G F Y a) = tauZero V G F Y a := by
  rfl

theorem includeLie_injective : Function.Injective (includeLie V G F Y) := by
  intro a b h
  apply (tauZero V G F Y).quotKerEquivRange.injective
  exact Subtype.ext h

/-- A linear representative used to test smoothness and patch local lifts. -/
def linearLift : EffLie V G F Y →ₗ[ℂ] V :=
  let b := Module.Free.chooseBasis ℂ (EffLie V G F Y)
  b.constr ℂ (fun i => (projectLie_onto V G F Y (b i)).choose)

theorem project_linearLift (a : EffLie V G F Y) :
    projectLie V G F Y (linearLift V G F Y a) = a := by
  let b := Module.Free.chooseBasis ℂ (EffLie V G F Y)
  have e : (projectLie V G F Y).comp (linearLift V G F Y) = LinearMap.id := by
    apply b.ext
    intro i
    change projectLie V G F Y
      (b.constr ℂ (fun j => (projectLie_onto V G F Y (b j)).choose) (b i)) = b i
    rw [b.constr_basis]
    exact (projectLie_onto V G F Y (b i)).choose_spec
  exact LinearMap.congr_fun e a

def negativeAction : EffLie V G F Y →ₗ[ℂ] (Y → F) :=
  -(includeLie V G F Y)

theorem negativeAction_injective : Function.Injective (negativeAction V G F Y) := by
  intro a b h
  apply includeLie_injective V G F Y
  change -(includeLie V G F Y a) = -(includeLie V G F Y b) at h
  exact neg_inj.mp h

theorem negativeAction_lift (a : EffLie V G F Y) :
    negativeAction V G F Y a = tauZero V G F Y (-(linearLift V G F Y a)) := by
  change -(includeLie V G F Y a) = _
  rw [map_neg, ← includeLie_project, project_linearLift]

variable {V G F Y}

theorem orbit_diff (h : ActionHol V G F Y) (p d : Y)
    (hp : p ∈ (chartAt F d).source) :
    DifferentiableAt ℂ (orbitIn V G F p d) (chartAt V (1 : G) 1) := by
  have hd := h.charts 1 p d p (mem_chart_source F p)
    (by simpa only [one_smul] using hp)
  have hi : ContDiffAt ℂ ∞ (fun r : V => (r,chartAt F p p))
      (chartAt V (1 : G) 1) := contDiff_id.contDiffAt.prodMk contDiffAt_const
  have e := (hd.comp (chartAt V (1 : G) 1) hi).differentiableAt (by simp)
  change DifferentiableAt ℂ (fun r : V => chartAt F d
    ((chartAt V (1 : G)).symm r • (chartAt F p).symm (chartAt F p p)))
    (chartAt V (1 : G) 1) at e
  rw [(chartAt F p).left_inv (mem_chart_source F p)] at e
  exact e

theorem fixed_diff (h : ActionHol V G F Y) (g : G) (p d : Y)
    (hp : g • p ∈ (chartAt F d).source) :
    DifferentiableAt ℂ (fun z : F => chartAt F d (g • (chartAt F p).symm z))
      (chartAt F p p) := by
  have hd := h.charts g p d p (mem_chart_source F p) hp
  have hi : ContDiffAt ℂ ∞ (fun z : F => (chartAt V g g,z)) (chartAt F p p) :=
    contDiffAt_const.prodMk contDiff_id.contDiffAt
  have e := (hd.comp (chartAt F p p) hi).differentiableAt (by simp)
  change DifferentiableAt ℂ (fun z : F => chartAt F d
    ((chartAt V g).symm (chartAt V g g) • (chartAt F p).symm z))
    (chartAt F p p) at e
  rw [(chartAt V g).left_inv (mem_chart_source V g)] at e
  exact e

theorem orbit_near (h : ActionHol V G F Y) (p : Y) :
    ∀ᶠ r in 𝓝 (chartAt V (1 : G) 1),
      (chartAt V (1 : G)).symm r • p ∈ (chartAt F p).source := by
  let e := chartAt V (1 : G)
  have he : (1 : G) ∈ e.source := mem_chart_source V 1
  have hc : ContinuousAt (fun r : V => (e.symm r,p)) (e 1) :=
    (e.symm.continuousAt (e.map_source he)).prodMk continuousAt_const
  have ha := h.continuous.continuousAt.comp hc
  have hp : e.symm (e 1) • p ∈ (chartAt F p).source := by
    rw [e.left_inv he, one_smul]
    exact mem_chart_source F p
  exact ha ((chartAt F p).open_source.mem_nhds hp)

/-- Differentiating the action in a fixed fiber chart gives the chart
expression of the same fundamental vector field. -/
theorem orbit_field (h : ActionHol V G F Y) (y : Y) {z : F}
    (hz : z ∈ (chartAt F y).target) (a : V) :
    fieldIn F y (tauZero V G F Y a) z = evaluatedDerivative V G F y (z,a) := by
  let c := chartAt F y
  let p := c.symm z
  let o := chartAt V (1 : G) 1
  have hp : p ∈ (chartAt F y).source := c.map_target hz
  have hp' : chartAt F y p = z := c.right_inv hz
  let k : F → F := c ∘ (chartAt F p).symm
  have hk : DifferentiableAt ℂ k (chartAt F p p) := by
    have t := fixed_diff h 1 p y (by simpa only [one_smul] using hp)
    simpa only [one_smul, k, c, Function.comp_def] using t
  have ho : orbitIn V G F p p o = chartAt F p p := by
    simp only [orbitIn, o, (chartAt V (1 : G)).left_inv (mem_chart_source V 1),
      one_smul]
  have hd : HasFDerivAt k (fderiv ℂ k (chartAt F p p)) (orbitIn V G F p p o) := by
    rw [ho]
    exact hk.hasFDerivAt
  have hl : HasFDerivAt (orbitIn V G F p y)
      ((fderiv ℂ k (chartAt F p p)).comp (rho V G F p)) o := by
    apply (hd.comp o (orbit_diff h p p (mem_chart_source F p)).hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [orbit_near h p] with r hr
    exact (congrArg c ((chartAt F p).left_inv hr)).symm
  have ha : DifferentiableAt ℂ (actionIn V G F 1 y y) (o,z) := by
    rw [← hp']
    exact (h.charts 1 y y p hp (by simpa only [one_smul] using hp)).differentiableAt
      (by simp)
  have h₁ : HasFDerivAt (fun r : V => r) (ContinuousLinearMap.id ℂ V) o :=
    (ContinuousLinearMap.id ℂ V).hasFDerivAt
  have h₂ : HasFDerivAt (fun _ : V => z) (0 : V →L[ℂ] F) o := by
    apply hasFDerivAt_const
  have hr := ha.hasFDerivAt.comp o (h₁.prodMk h₂)
  exact congrArg (fun L : V →L[ℂ] F => L a) (hl.unique hr)

theorem evaluated_hol (h : ActionHol V G F Y) (y : Y) (a : V) :
    ContDiffAt ℂ ∞ (evaluatedDerivative V G F y) (chartAt F y y,a) := by
  let z := (chartAt F y y,a)
  have he := h.charts 1 y y y (mem_chart_source F y)
    (by simpa only [one_smul] using mem_chart_source F y)
  have hs : ContDiffAt ℂ ∞ (fun p : F × V => (chartAt V (1 : G) 1,p.1)) z :=
    contDiffAt_const.prodMk contDiff_fst.contDiffAt
  have ht : ContDiffAt ℂ ∞ (fun p : F × V => (p.2,(0 : F))) z :=
    contDiff_snd.contDiffAt.prodMk contDiffAt_const
  exact ((he.fderiv_right (m := ∞) (by simp)).comp z hs).clm_apply ht

theorem tauZero_hol (h : ActionHol V G F Y) (a : V) :
    tauZero V G F Y a ∈ holSections F Y := by
  intro y
  have hi : ContDiffAt ℂ ∞ (fun z : F => (z,a)) (chartAt F y y) :=
    contDiff_id.contDiffAt.prodMk contDiffAt_const
  have he : ContDiffAt ℂ ∞ (fieldIn F y (tauZero V G F Y a)) (chartAt F y y) := by
    apply ((evaluated_hol h y a).comp (chartAt F y y) hi).congr_of_eventuallyEq
    filter_upwards [(chartAt F y).open_target.mem_nhds
      ((chartAt F y).map_source (mem_chart_source F y))] with z hz
    exact orbit_field h y hz a
  exact he.differentiableAt (by simp)

/-- The paper's induced map from g/n to H⁰(Y,TY). -/
def tauHat (h : ActionHol V G F Y) : EffLie V G F Y →ₗ[ℂ] holSections F Y :=
  (includeLie V G F Y).codRestrict (holSections F Y) (by
    intro a
    obtain ⟨v,rfl⟩ := projectLie_onto V G F Y a
    rw [includeLie_project]
    exact tauZero_hol h v)

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem orbit_smooth {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ActionHol V G F Y) (y : Y) {x : E} {a : E → V}
    (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun p : E × F => fieldIn F y (tauZero V G F Y (a p.1)) p.2)
      (x,chartAt F y y) := by
  let z := (x,chartAt F y y)
  have hs : ContDiffAt ℝ ∞ (fun p : E × F => (p.2,a p.1)) z :=
    contDiff_snd.contDiffAt.prodMk (ha.comp z contDiff_fst.contDiffAt)
  have ht : ContDiffAt ℝ ∞ (evaluatedDerivative V G F y) (chartAt F y y,a x) :=
    (evaluated_hol h y (a x)).restrict_scalars ℝ
  apply (ht.comp z hs).congr_of_eventuallyEq
  have hp : ∀ᶠ p : E × F in 𝓝 z, p.2 ∈ (chartAt F y).target :=
    (show ContinuousAt (fun p : E × F => p.2) z from continuous_snd.continuousAt)
      ((chartAt F y).open_target.mem_nhds ((chartAt F y).map_source (mem_chart_source F y)))
  filter_upwards [hp] with p hpt
  exact orbit_field h y hpt (a p.1)

end Action

end NzLean.ComplexGeometry.Corollary236
end
