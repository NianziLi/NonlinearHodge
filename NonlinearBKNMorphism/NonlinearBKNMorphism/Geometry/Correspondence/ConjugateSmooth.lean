import NonlinearBKNMorphism.Geometry.Correspondence.ProjectedFields
import NonlinearBKNMorphism.Geometry.Linearization.SmoothSplittings

/-!
# Smoothness of the conjugate Higgs field from its real generators

The real generator is half the difference of the Higgs pair. Its
local representative is smooth on each adapted chart and real-linear
in the base direction. Smoothness of the conjugate tensor follows
by recovering its real and imaginary parts on every moving input.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

attribute [local instance 100] LieRing.ofAssociativeRing



open Filter

namespace GeometricData

variable {m : FiberComoment B V P.f} (d : GeometricData g H θ θbar m x U ι)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

omit [Nontrivial F] in
include d in
theorem generator_smooth_at (b : B) :
    SmoothTangentAt B V (generators θ θbar (P.f x) b) x := by
  let p := d.charts.p d.i
  let e := chartAt (B × V) x
  let f := e ∘ p
  let Z := d.R b d.i
  let V₀ (t : B × F) : B × F := (0,Z.val t)
  have ht : d.t ∈ p.source := d.charts.mem d.i d.mem
  have he : p d.t = x := d.point
  have hp : ContMDiffAt 𝓘(ℝ,B × F) IX ∞ p d.t := d.charts.forward d.mem d.i
  have hq : ContMDiffAt IX 𝓘(ℝ,B × F) ∞ p.symm x := he ▸ d.charts.inverse d.mem d.i
  have ho : x ∈ e.source := mem_chart_source _ _
  have hc : ContMDiffOn IX IX ∞ e e.source := contMDiffOn_chart
  have hf : ContDiffAt ℝ ∞ f d.t := contMDiffAt_iff_contDiffAt.mp
    ((hc.contMDiffAt (e.open_source.mem_nhds ho)).comp_of_eq hp he)
  have hs : ContDiffAt ℝ ∞ V₀ d.t :=
    contDiffAt_const.prodMk (Z.property.1.smooth d.t d.mem)
  have hd := (hf.fderiv_right (m := ∞) (by simp)).clm_apply hs
  have hi : p.symm x = d.t := (congrArg p.symm he.symm).trans (p.left_inv ht)
  have hu : (U : Set (B × F)) ∈ 𝓝 (p.symm x) := hi.symm ▸ U.isOpen.mem_nhds d.mem
  apply ((contMDiffAt_iff_contDiffAt.mpr hd).comp_of_eq hq hi).congr_of_eventuallyEq
  filter_upwards [p.open_target.mem_nhds (he ▸ p.map_source ht),
    hq.continuousAt.preimage_mem_nhds hu, e.open_source.mem_nhds ho] with y hy hz hey
  have hy' := p.right_inv hy
  have hc' : MDifferentiableAt IX IX e (p (p.symm y)) := by
    rw [hy']
    exact (hc.contMDiffAt (e.open_source.mem_nhds hey)).mdifferentiableAt (by simp)
  have hp' : MDifferentiableAt 𝓘(ℝ,B × F) IX p (p.symm y) :=
    (d.charts.forward hz d.i).mdifferentiableAt (by simp)
  have hf' : fderiv ℝ f (p.symm y) =
      (D (B × V) (B × V) e (p (p.symm y))).comp (D (B × F) (B × V) p (p.symm y)) :=
    (mfderiv_eq_fderiv (𝕜 := ℝ)).symm.trans (mfderiv_comp _ hc' hp')
  have hl : D (B × F) (B × V) p (p.symm y) (V₀ (p.symm y)) =
      generators θ θbar (P.f x) b (p (p.symm y)) := d.generator b d.i _ hz
  rw [hy'] at hf' hl
  change D (B × V) (B × V) e y _ = fderiv ℝ f (p.symm y) (V₀ (p.symm y))
  rw [hf',ContinuousLinearMap.comp_apply,hl]

def evaluation (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (x y : X) : B →L[ℝ] (B × V) :=
  LinearMap.toContinuousLinearMap {
    toFun b := chartD B V x y (generators θ θbar (P.f x) b y)
    map_add' b a := by
      rw [map_add,Pi.add_apply,map_add]
    map_smul' r b := by
      rw [map_smul,Pi.smul_apply,map_smul]
      rfl }

omit [Nontrivial F] in
include d in
theorem evaluation_smooth :
    ContMDiffAt IX 𝓘(ℝ,B →L[ℝ] (B × V)) ∞ (evaluation θ θbar x) x := by
  let e := Module.finBasis ℝ B
  let I := Fin (Module.finrank ℝ B)
  let T : (B →L[ℝ] (B × V)) →ₗ[ℝ] (I → B × V) := {
    toFun := fun u i => u (e i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hin : Function.Injective T := by
    intro u v he
    have h : u.toLinearMap = v.toLinearMap := e.ext fun i => congrFun he i
    exact ContinuousLinearMap.ext fun a => DFunLike.congr_fun h a
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  let u := evaluation θ θbar x
  have ht : ContMDiffAt IX 𝓘(ℝ,I → B × V) ∞ (T ∘ u) x := by
    apply contMDiffAt_pi_module_iff.mpr
    exact fun i => d.generator_smooth_at (e i)
  have eq : L.toContinuousLinearMap ∘ (T ∘ u) = u := by
    funext y
    exact DFunLike.congr_fun hL (u y)
  change ContMDiffAt _ _ _ u x
  rw [← eq]
  exact (L.toContinuousLinearMap.contDiff.contMDiff _).comp x ht

omit [Nontrivial F] in
include d in
theorem smooth_intrinsic (b : X → B) (s : S) (hs : P.f x ∈ (chartAt B s).source)
    (hb : ContMDiffAt IX IB ∞
      (fun y => inChartD ℂ (chartAt B s) (P.f y) (b y)) x) :
    SmoothTangentAt B V (fun y => (realVertical P y (intrinsic θ θbar y (b y))).val) x := by
  let e := chartAt B (P.f x)
  let f := chartAt B s
  have he : P.f x ∈ e.source := mem_chart_source _ _
  have ce : ContMDiffOn IB IB ∞ e e.source := contMDiffOn_chart
  have ci : ContMDiffOn IB IB ∞ e.symm e.target := contMDiffOn_chart_symm
  have cf : ContMDiffOn IB IB ∞ f f.source := contMDiffOn_chart
  have fi : ContMDiffOn IB IB ∞ f.symm f.target := contMDiffOn_chart_symm
  have htr := transition_smooth e f (P.f x) he hs ce cf fi
  have hv := (htr.comp x (P.smooth x)).clm_apply hb
  apply (d.evaluation_smooth.clm_apply hv).congr_of_eventuallyEq
  filter_upwards [(P.smooth x).continuousAt.eventually (f.open_source.eventually_mem hs),
    (P.smooth x).continuousAt.eventually (transition_comp e f (P.f x) he hs ce ci fi)] with y hy h
  have hc : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 f (P.f y) :=
    contMDiffOn_chart.contMDiffAt (f.open_source.mem_nhds hy)
  have hr := (cf.contMDiffAt (f.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hbr : inChartD ℂ f (P.f y) (b y) = D B B f (P.f y) (b y) :=
    Linearization.Curved.base_deriv_real (hc.mdifferentiableAt one_ne_zero) hr _
  have heq : anchor e (P.f x) (P.f y)
      (transition e f (P.f x) (P.f y) (inChartD ℂ f (P.f y) (b y))) = b y := by
    rw [hbr]
    exact (DFunLike.congr_fun h (D B B f (P.f y) (b y))).trans
      (DFunLike.congr_fun (anchor_at f (P.f y) hy cf fi) (b y))
  let C (a : B) := chartD B V x y (realVertical P y (intrinsic θ θbar y a)).val
  exact congrArg C heq.symm

omit [Nontrivial F] in
include d in
private theorem real_part (b : X → B) (s : S) (hs : P.f x ∈ (chartAt B s).source)
    (hb : ContMDiffAt IX IB ∞
      (fun y => inChartD ℂ (chartAt B s) (P.f y) (b y)) x)
    (hi : ContMDiffAt IX IB ∞
      (fun y => inChartD ℂ (chartAt B s) (P.f y) (Complex.I • b y)) x) :
    SmoothTangentAt B V (fun y => vr (θbar y (baseBar (b y))).val) x := by
  have h₀ : SmoothBaseAt B V P.f (fun y => incl10 (b y)) x :=
    ⟨s,hs,hb,by
      change ContMDiffAt IX IB ∞ (fun y => inChartD ℂ (chartAt B s) (P.f y) (-(Complex.I • b y))) x
      simp only [map_neg]
      exact hi.neg⟩
  have h₁ := (θ.smooth b x h₀).1
  have h₂ := d.smooth_intrinsic b s hs hb
  unfold SmoothTangentAt at *
  apply (h₁.sub (h₂.add h₂)).congr_of_eventuallyEq
  filter_upwards with y
  have he : θbar y (baseBar (b y)) = θ.field y (b y) -
      (intrinsic θ θbar y (b y) + intrinsic θ θbar y (b y)) := by
    unfold intrinsic
    module
  simp only [he,realVertical,sub_eq_add_neg,Submodule.coe_add,Submodule.coe_neg,vr_add,
    vr_neg,map_add,map_neg,Pi.add_apply]

omit [Nontrivial F] in
theorem smooth_conjugate {W : X → Opens (B × F)} {J : X → Type j}
    (q : (y : X) → GeometricData g H θ θbar m y (W y) (J y)) :
    SmoothConjugateField P θbar := by
  intro a y ha
  obtain ⟨s,hs,hb,hi⟩ := ha
  let b (z : X) := vr (a z).val
  have e (z : X) : a z = baseBar (b z) := by
    apply Subtype.ext
    obtain ⟨v,hv⟩ := (a z).property
    unfold b
    rw [← hv]
    rfl
  have h₁ : ContMDiffAt IX IB ∞ (fun z => inChartD ℂ (chartAt B s) (P.f z) (b z)) y := hb
  have h₂ : ContMDiffAt IX IB ∞
      (fun z => inChartD ℂ (chartAt B s) (P.f z) (Complex.I • b z)) y := by
    simp_rw [e] at hi
    exact hi
  have h₃ : ContMDiffAt IX IB ∞
      (fun z => inChartD ℂ (chartAt B s) (P.f z) (Complex.I • Complex.I • b z)) y := by
    simpa only [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] using
      (show ContMDiffAt IX IB ∞ (fun z => inChartD ℂ (chartAt B s) (P.f z) (-(b z))) y by
        simp only [map_neg]
        exact h₁.neg)
  have hr := (q y).real_part b s hs h₁ h₂
  have hi' := (q y).real_part (fun z => Complex.I • b z) s hs h₂ h₃
  simp_rw [e]
  refine ⟨hr,?_⟩
  unfold SmoothTangentAt at hi' ⊢
  apply hi'.congr_of_eventuallyEq
  filter_upwards with z
  rw [map_smulₛₗ,Complex.conj_I,neg_smul,map_neg,map_smul,Submodule.coe_neg,Submodule.coe_smul_of_tower,
    vr_neg,vr_smul,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_sub,neg_neg]

end GeometricData

end NonlinearBKNMorphism.Graphs.Hamiltonian
