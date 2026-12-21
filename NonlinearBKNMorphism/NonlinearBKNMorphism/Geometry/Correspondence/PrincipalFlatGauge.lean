import NonlinearBKNMorphism.Geometry.Correspondence.PathHorizontalHol
import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalEquations
import NonlinearBKNMorphism.Geometry.Correspondence.ComplexInfinitesimal

/-!
# The flat gauge of a principal connection on the path quotient

Fix a local branch of the path cover. In the resulting flat frame the
reduced connection differs from the horizontal lift of the monodromy
by the infinitesimal action of a single Lie algebra valued form.
Its principal Higgs equations are pushed to the associated bundle.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L


open Filter Global Hamiltonian GeometricData Sections FiberFrame
open NzLean.DifferentialGeometry.Lemma232

namespace Axes

set_option maxHeartbeats 1200000

def rescale (i : Y) : V ≃ₜ V where
  toFun z := chartAt V i i + radius L i • z
  invFun z := (radius L i)⁻¹ • (z - chartAt V i i)
  left_inv z := by simp [inv_smul_smul₀ (radius_ne L i)]
  right_inv z := by simp [smul_inv_smul₀ (radius_ne L i),add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_id.const_smul _)
  continuous_invFun := (continuous_id.sub continuous_const).const_smul _

def fiberChart (i : Y) : OpenPartialHomeomorph Y V :=
  (chartAt V i).trans (rescale L i).symm.toOpenPartialHomeomorph

theorem fiberChart_mem (x : X) (i : Y) {t : A} (ht : t ∈ domain L x) :
    t.2 ∈ (fiberChart L i).target := ⟨Set.mem_univ _,(in_domain L x i ht).2.1.2⟩

theorem fiberChart_smooth (i : Y) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fiberChart L i) (fiberChart L i).source := by
  have hu : ContDiff ℂ ∞ (rescale L i).symm :=
    (contDiff_id.sub contDiff_const).const_smul _
  intro z hz
  exact (((hu.restrict_scalars ℝ).contMDiff.contMDiffAt).comp z
    ((contMDiffOn_chart (I := 𝓘(ℝ,V)) (x := i) (n := ∞)).contMDiffAt
      ((chartAt V i).open_source.mem_nhds hz.1))).contMDiffWithinAt

theorem fiberChart_hol (i : Y) :
    MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,V) (fiberChart L i) (fiberChart L i).source := by
  have hu : Differentiable ℂ (rescale L i).symm :=
    (differentiable_id.sub (differentiable_const _)).const_smul _
  intro z hz
  exact ((hu.mdifferentiable _).comp z
    ((mdifferentiable_chart (I := 𝓘(ℂ,V)) i).mdifferentiableAt hz.1)).mdifferentiableWithinAt

theorem fiberChart_inv_hol (i : Y) :
    MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,V) (fiberChart L i).symm (fiberChart L i).target := by
  have hu : Differentiable ℂ (rescale L i) := (differentiable_id.const_smul _).const_add _
  intro z hz
  exact (((mdifferentiable_chart (I := 𝓘(ℂ,V)) i).symm.mdifferentiableAt hz.2).comp
    z (hu.mdifferentiable z)).mdifferentiableWithinAt

theorem fiberChart_inv_smooth (i : Y) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fiberChart L i).symm (fiberChart L i).target := by
  have hu : ContDiff ℂ ∞ (rescale L i) := contDiff_const.add (contDiff_id.const_smul _)
  intro z hz
  exact (((contMDiffOn_chart_symm (I := 𝓘(ℝ,V)) (x := i) (n := ∞)).contMDiffAt
    ((chartAt V i).open_target.mem_nhds hz.2)).comp z
    ((hu.restrict_scalars ℝ).contMDiff z)).contMDiffWithinAt

variable [Nonempty L.Y.carrier] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]

theorem fiber_push (x : X) (i : Y) {z : A} (hz : z ∈ domain L x) (a : E) :
    D A A (param L x i) z (0,chartField G E (fiberChart L i) z.2 a) =
      (((dev).vf (slicePath L x z.1) (sliceFiber L i z.2)
        (fundamental G E V (sliceFiber L i z.2) a)).val : A) := by
  let j : V → A := fun v => (z.1,v)
  let p := slicePath L x z.1
  let g := (atlas K).point L p
  let e := fiberChart L i
  have hh := (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2)
  have hf := ((family L x).forward hz i).mdifferentiableAt (by simp)
  have ht := fiberChart_mem L x i hz
  have hc := (fiberChart_inv_smooth L i).contMDiffAt (e.open_target.mem_nhds ht)
  have he := mfderiv_comp z.2 (f := j) (g := param L x i) hf
    (show MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) j z.2 from hh.differentiableAt.mdifferentiableAt)
  have eq : param L x i ∘ j = g ∘ e.symm := rfl
  have hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ g := real_smooth ((atlas K).point_hol L p)
  rw [eq,mfderiv_comp _ ((hg _).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at he
  have hv : fderiv ℝ j z.2 = _ := hh.fderiv
  rw [hv] at he
  let w := fundamental G E V (e.symm z.2) a
  have h₁ : D V V e.symm z.2 (chartField G E e z.2 a) = w :=
    FiberFrame.chart_inverse e (fiberChart_smooth L i) (fiberChart_inv_smooth L i) z.2 ht w
  exact (DFunLike.congr_fun he.symm (chartField G E e z.2 a)).trans
    (congrArg (D V A g (e.symm z.2)) h₁)

variable (H₀ : Sections.RealConnection K.S.model L.Y.model (monodromyBundle L).f)

/-- A Lie algebra valued one-form read on the sheet, before any fiber
coordinates have been applied. -/
def InFlatFrame (x : X) (α : B → B →ₗ[ℝ] E) : Prop :=
  ∀ s, s ∈ (fun b => origin L x + b) ⁻¹' ((baseChart L x).target ∩
    (baseChart L x).symm ⁻¹' (atlas K).sheet (path L x)) →
    ∀ y : Y, ∀ a : B,
      let p := slicePath L x s
      let z := (atlas K).point L p y
      (lifts (P := bundleP) H₀ ((bundleP).f x) a z : A) -
        (lifts (P := bundleP) (realConnection L) ((bundleP).f x) a z : A) =
        (((dev).vf p y (fundamental G E V y (α s a))).val : A)

theorem read_flat (x : X) {α : B → B →ₗ[ℝ] E} (ha : InFlatFrame L H₀ x α)
    (i : Y) {t : A} (ht : t ∈ domain L x) (a : B) :
    (coordinates L H₀ x).horizontalPart i t a = chartField G E (fiberChart L i) t.2 (α t.1 a) := by
  let u := param L x i t
  let C := D A A (param L x i).symm u
  let b := chartField G E (fiberChart L i) t.2 (α t.1 a)
  have hd : (family L x).push (lifts (P := bundleP) H₀ ((bundleP).f x)) a i t -
      (family L x).push (lifts (P := bundleP) (realConnection L) ((bundleP).f x)) a i t =
      (0,b) := by
    have he := ha t.1 ht.1 (sliceFiber L i t.2) a
    refine (map_sub C _ _).symm.trans ((congrArg C he).trans ?_)
    rw [← fiber_push L x i ht]
    exact (family L x).dq_dp ht i _
  rw [flat_push L x i t ht a] at hd
  have he := congrArg Prod.snd hd
  rw [Prod.snd_sub,sub_zero] at he
  exact he

variable [FiniteDimensional ℂ E]
    [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]

/-- The three integrability equations in the associated charts are
a consequence of the corresponding equations on the principal bundle. -/
theorem flat_equations
    (horb : ∀ y : Y, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y))
    (x : X) {α : B → B →ₗ[ℝ] E} (ha : InFlatFrame L H₀ x α)
    (hh : ∀ s, s ∈ (fun b => origin L x + b) ⁻¹' ((baseChart L x).target ∩
      (baseChart L x).symm ⁻¹' (atlas K).sheet (path L x)) →
        PrincipalEquations.At (commutator G) α s) :
    (coordinates L H₀ x).FlatEquations := by
  intro i t ht a b
  have h₀ := fiberChart_mem L x i ht
  have h₁ : ∀ᶠ z in 𝓝 t, ∀ v, (coordinates L H₀ x).horizontalPart i z v =
      chartField G E (fiberChart L i) z.2 (α z.1 v) :=
    ((domain L x).isOpen.eventually_mem ht).mono fun _ hz => read_flat L H₀ x ha i hz
  have h₂ := ((fiberChart L i).open_target.eventually_mem h₀).mono fun z hz =>
    chartField_smul (fiberChart L i) horb (fiberChart_smooth L i) (fiberChart_hol L i) z hz
  exact (coordinates L H₀ x).of_principal (hh _ ht.1) h₁ h₂
    (chartField_bracket (fiberChart L i) (actionHol L) (fiberChart_smooth L i)
      (fiberChart_hol L i) (fiberChart_inv_hol L i) _ h₀) a b

end Axes
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
