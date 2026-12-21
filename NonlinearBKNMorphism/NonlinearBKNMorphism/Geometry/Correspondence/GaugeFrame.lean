import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryFiberSimpson
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarProduct
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Change of a centered product frame by a smooth gauge

The derivative of the action by the gauge is triangular, with identity
diagonal. The inverse frame acts by the inverse group element. Its graph
uses the signed infinitesimal action on the antilinear part of the gauge.
-/

noncomputable section

open Filter NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54 NzLean.Arithmetic.AssociatedTau
open NonlinearBKNMorphism.Dolbeault
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonRealization.GaugeFrame

universe u v

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable (G Y : ComplexManifold.{u}) [Group G.carrier] [MulAction G.carrier Y.carrier]
    {E : Type v}
    (g : E → G.carrier) (y : Y.carrier)

local notation "V" => Y.model
local notation "A" => G.model
local notation "a" => (chartAt G.model (1 : G.carrier))
local notation "c" => (chartAt Y.model y)

/-- The product map from the moving coordinates to the original coordinates. -/
def backward (z : E × V) : E × V := (z.1,c (g z.1 • (c).symm z.2))

/-- The original coordinates expressed in the moving frame. -/
def direct (z : E × V) : E × V := (z.1,c ((g z.1)⁻¹ • (c).symm z.2))

variable {x : E} (h₀ : g x = 1)

include h₀ in
theorem backward_center : backward G Y g y (x,c y) = (x,c y) := by
  simp only [backward,h₀,(c).left_inv (mem_chart_source _ _),one_smul]

include h₀ in
theorem direct_center : direct G Y g y (x,c y) = (x,c y) := by
  simp only [direct,h₀,inv_one,(c).left_inv (mem_chart_source _ _),one_smul]

variable (hy : HolAction G Y) [NormedAddCommGroup E]

include hy in
private theorem action_diff :
    DifferentiableAt ℂ (actionAt G Y y) (0,0) := by
  let q : A × V := (a 1,c y)
  let F : A × V → V := fun z => c ((a).symm z.1 • (c).symm z.2)
  have hm : (1 : G.carrier) • y ∈ (c).source := by rw [one_smul]; exact mem_chart_source _ _
  have hf : DifferentiableAt ℂ F q := (hy 1 y y hm).2.differentiableAt (by simp)
  have hf' : DifferentiableAt ℂ F ((0,0) + q) := by
    rw [show ((0,0) : A × V) = 0 from rfl,zero_add]
    exact hf
  exact (hf'.comp (0,0) (differentiableAt_id.add_const q)).sub_const (c y)

include hy in
private theorem action_domain {f : E → G.carrier} {x : E} (hf : ContinuousAt f x)
    (h : f x = 1) :
    ∀ᶠ z in 𝓝 (x,c y), f z.1 • (c).symm z.2 ∈ (c).source := by
  have hp : (1 : G.carrier) • y ∈ (c).source := by rw [one_smul]; exact mem_chart_source _ _
  have ht : f x ∈ (a).source := by rw [h]; exact mem_chart_source _ _
  have hs : ContinuousAt (fun z : E × V => f z.1) (x,c y) :=
    hf.comp continuousAt_fst
  have hd : Tendsto (fun z : E × V => (a (f z.1),z.2)) (𝓝 (x,c y)) (𝓝 (a 1,c y)) := by
    have h' : ContinuousAt (fun z : E × V => (a (f z.1),z.2)) (x,c y) :=
      (((a).continuousAt ht).comp (f := fun z : E × V => f z.1) (x := (x,c y)) hs).prodMk continuousAt_snd
    simpa only [h] using h'.tendsto
  filter_upwards [hd.eventually (hy 1 y y hp).1,
    hs.eventually ((a).open_source.eventually_mem ht)] with z hz hz'
  change (a).symm (a (f z.1)) • (c).symm z.2 ∈ (c).source at hz
  rwa [(a).left_inv hz'] at hz

include hy in
private theorem backward_continuous {f : E → G.carrier} {x : E} (hf : ContinuousAt f x)
    (h : f x = 1) :
    ContinuousAt (backward G Y f y) (x,c y) := by
  have ht : f x ∈ (a).source := by rw [h]; exact mem_chart_source _ _
  have hs : ContinuousAt (fun z : E × V => f z.1) (x,c y) :=
    hf.comp continuousAt_fst
  let m := fun z : E × V => (a (f z.1) - a 1,z.2 - c y)
  have hm : ContinuousAt m (x,c y) :=
    ((((a).continuousAt ht).comp (f := fun z : E × V => f z.1) (x := (x,c y)) hs).sub continuousAt_const).prodMk
      (continuousAt_snd.sub continuousAt_const)
  have ha : ContinuousAt (actionAt G Y y) (m (x,c y)) := by
    simp only [m,h,sub_self]
    exact (action_diff G Y y hy).continuousAt
  refine (continuousAt_fst.prodMk ((ha.comp hm).add (continuousAt_const (y := c y)))).congr ?_
  filter_upwards [hs.eventually ((a).open_source.eventually_mem ht)] with z hz
  symm
  change (z.1,c (f z.1 • (c).symm z.2)) =
    (z.1,c ((a).symm (a (f z.1) - a 1 + a 1) • (c).symm (z.2 - c y + c y)) - c y + c y)
  rw [sub_add_cancel,sub_add_cancel,sub_add_cancel,(a).left_inv hz]

section Inverse

variable [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] (hc : ContinuousAt g x)

include hc in
private theorem inv_continuous : ContinuousAt (fun b => (g b)⁻¹) x := by
  have hi : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,A) ∞ (fun h : G.carrier => h⁻¹) (g x) :=
    contMDiffAt_id.inv
  exact hi.continuousAt.comp hc

include hc hy h₀

theorem direct_continuous : ContinuousAt (direct G Y g y) (x,c y) :=
  backward_continuous G Y y hy (inv_continuous G g hc) (by rw [h₀,inv_one])

theorem backward_direct :
    ∀ᶠ z in 𝓝 (x,c y), backward G Y g y (direct G Y g y z) = z := by
  have ht : ContinuousAt (Prod.snd : E × V → V) (x,c y) := continuousAt_snd
  filter_upwards [action_domain G Y y hy (inv_continuous G g hc) (by rw [h₀,inv_one]),
    ht.eventually ((c).open_target.eventually_mem ((c).map_source (mem_chart_source _ _)))]
    with z hz hz'
  change (z.1,c (g z.1 • (c).symm (c ((g z.1)⁻¹ • (c).symm z.2)))) = z
  rw [(c).left_inv hz,smul_inv_smul,(c).right_inv hz']

omit [LieGroup 𝓘(ℂ,A) ∞ G.carrier] in
theorem direct_backward :
    ∀ᶠ z in 𝓝 (x,c y), direct G Y g y (backward G Y g y z) = z := by
  have ht : ContinuousAt (Prod.snd : E × V → V) (x,c y) := continuousAt_snd
  filter_upwards [action_domain G Y y hy hc h₀,
    ht.eventually ((c).open_target.eventually_mem ((c).map_source (mem_chart_source _ _)))]
    with z hz hz'
  change (z.1,c ((g z.1)⁻¹ • (c).symm (c (g z.1 • (c).symm z.2)))) = z
  rw [(c).left_inv hz,inv_smul_smul,(c).right_inv hz']

end Inverse

private def orbitD : A →L[ℂ] V :=
  (fderiv ℂ (actionAt G Y y) (0,0)).comp (ContinuousLinearMap.inl ℂ A V)

include hy in
private theorem action_deriv (r : A) (u : V) :
    fderiv ℂ (actionAt G Y y) (0,0) (r,u) = u + orbitD G Y y r := by
  let i := ContinuousLinearMap.inr ℂ A V
  have h : actionAt G Y y ∘ i =ᶠ[𝓝 (0 : V)] id := by
    filter_upwards [centered_fromCenter Y y] with z hz
    change actionAt G Y y (0,z) = z
    rw [actionAt_apply]
    change centered Y y (fromCenter G 1 0 • fromCenter Y y z) = z
    rw [fromCenter_zero,one_smul,hz]
  have hd := ((action_diff G Y y hy).hasFDerivAt.comp (0 : V)
    (i.hasFDerivAt (x := 0))).congr_of_eventuallyEq h.symm
  have he : fderiv ℂ (actionAt G Y y) (0,0) (0,u) = u :=
    DFunLike.congr_fun (hd.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : V))) u
  rw [show (r,u) = (0,u) + (r,0) by simp,map_add,he]
  rfl

variable [NormedSpace ℝ E] [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

def derivative (x : E) : (E × V) ≃L[ℝ] E × V :=
  ((ContinuousLinearEquiv.refl ℝ E).skewProd (ContinuousLinearEquiv.refl ℝ V)
    (((orbitD G Y y).restrictScalars ℝ).comp (fderiv ℝ (fun z => a (g z)) x))).symm

theorem derivative_apply (x v : E) (u : V) :
    derivative G Y g y x (v,u) =
      (v,u - orbitD G Y y (fderiv ℝ (fun z => a (g z)) x v)) := rfl

theorem vertical (x : E) (u : V) : derivative G Y g y x (0,u) = (0,u) := by
  rw [derivative_apply,map_zero,map_zero,sub_zero]

attribute [local instance] Submersion.underlyingRealManifold

variable (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ g x)

include hg h₀ in
private theorem coord_diff : DifferentiableAt ℝ (fun z => a (g z)) x := by
  have he : g x ∈ (a).source := by rw [h₀]; exact mem_chart_source _ _
  have ha : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (a) (g x) :=
    contMDiffOn_chart.contMDiffAt ((a).open_source.mem_nhds he)
  exact (contMDiffAt_iff_contDiffAt.mp (ha.comp x hg)).differentiableAt (by simp)

include hg h₀ hy in
theorem dinv :
    HasFDerivAt (backward G Y g y) (derivative G Y g y x).symm.toContinuousLinearMap
      (x,c y) := by
  let m := fun z : E × V => (a (g z.1) - a 1,z.2 - c y)
  let j := fun b => a (g b)
  let d := fderiv ℝ j x
  let b : E × V := (x,c y)
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := b)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := b)
  have hm : HasFDerivAt m ((d.comp (ContinuousLinearMap.fst ℝ E V)).prod
      (ContinuousLinearMap.snd ℝ E V)) b :=
    ((((coord_diff G g h₀ hg).hasFDerivAt.comp b h₁).sub_const (a 1)).prodMk
      (h₂.sub_const (c y)))
  have hact : HasFDerivAt (actionAt G Y y)
      ((fderiv ℂ (actionAt G Y y) (0,0)).restrictScalars ℝ) (m b) := by
    simp only [b,m,h₀,sub_self]
    exact (action_diff G Y y hy).hasFDerivAt.restrictScalars ℝ
  have hd := h₁.prodMk ((hact.comp b hm).add_const (c y))
  have ht : g x ∈ (a).source := by rw [h₀]; exact mem_chart_source _ _
  have hs : ContinuousAt (fun z : E × V => g z.1) b := hg.continuousAt.comp continuousAt_fst
  have he : backward G Y g y =ᶠ[𝓝 b] fun z => (z.1,actionAt G Y y (m z) + c y) := by
    filter_upwards [hs.eventually ((a).open_source.eventually_mem ht)] with z hz
    change (z.1,c (g z.1 • (c).symm z.2)) =
      (z.1,c ((a).symm (a (g z.1) - a 1 + a 1) • (c).symm (z.2 - c y + c y)) - c y + c y)
    rw [sub_add_cancel,sub_add_cancel,sub_add_cancel,(a).left_inv hz]
  convert hd.congr_of_eventuallyEq he using 1
  apply ContinuousLinearMap.ext
  rintro ⟨v,u⟩
  exact Prod.ext rfl (action_deriv G Y y hy (d v) u).symm

include hg h₀ hy in
theorem hasDeriv [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] :
    HasFDerivAt (direct G Y g y) (derivative G Y g y x).toContinuousLinearMap (x,c y) := by
  apply HasFDerivAt.of_local_left_inverse (f' := (derivative G Y g y x).symm)
    (direct_continuous G Y g y h₀ hy hg.continuousAt) _ (backward_direct G Y g y h₀ hy hg.continuousAt)
  rw [direct_center G Y g y h₀]
  exact dinv G Y g y h₀ hy hg

variable [NormedSpace ℂ E]

include h₀ in
theorem graph (v : E) :
    let D := derivative G Y g y x
    let Γ := actionField G Y (-barD (fun z => a (g z * (g x)⁻¹)) x v) y
    D (v,0) + Complex.I • D (Complex.I • v,0) + (2 : ℝ) • D (0,Γ) = 0 := by
  let j := fun z => a (g z)
  let d := fderiv ℝ j x
  let R := orbitD G Y y
  have hΓ : (2 : ℝ) • actionField G Y (-barD (fun z => a (g z * (g x)⁻¹)) x v) y =
      R (d v) + Complex.I • R (d (Complex.I • v)) := by
    simp only [h₀,inv_one,mul_one]
    change (2 : ℝ) • -R (-barD j x v) = _
    rw [map_neg,neg_neg]
    change (2 : ℝ) • (R.restrictScalars ℝ) ((2 : ℝ)⁻¹ • (d v + Complex.I • d (Complex.I • v))) = _
    rw [map_smul,smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    change R (d v + Complex.I • d (Complex.I • v)) = _
    rw [map_add,map_smul]
  dsimp only
  rw [vertical,derivative_apply,derivative_apply]
  apply Prod.ext
  · change v + Complex.I • (Complex.I • v) + (2 : ℝ) • (0 : E) = 0
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero,add_zero]
  · change 0 - R (d v) + Complex.I • (0 - R (d (Complex.I • v))) +
      (2 : ℝ) • actionField G Y (-barD (fun z => a (g z * (g x)⁻¹)) x v) y = 0
    rw [hΓ,zero_sub,zero_sub,smul_neg,← neg_add,neg_add_cancel]

end ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonRealization.GaugeFrame
