import NonlinearBKNMorphism.Geometry.Subfibrations.ImmersedKahler
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothProjection

/-!
# The split Hermitian form of an immersed family

Start with the vertical restriction of the inducing form and a smooth
complex splitting of the source projection. The resulting metric is
positive for every positive horizontal scale, including in relative
dimension zero. The immersion need only be holomorphic along the fibers.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

variable {Ω : Subfibrations.TwoForm (B × V) X}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    (F : ImmersedFamily I D T)
    (res : ∀ (x : X) (v w : verticalSpace B V P.f x),
      bilinear (Global.val Ω x) v.val w.val = ((m x).form v w).im)

open Filter Set Bundle
open scoped Topology

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]

local instance : IsManifold 𝓘(ℝ,D) ∞ T := Graphs.realBaseSmooth D T
local instance : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D

/-- A pure horizontal lifting. Its vertical projector is smooth as
a map of real tangent bundles. -/
structure PureLift (F : ImmersedFamily I D T) where
  lift : T → B →ₗ[ℂ] D
  right : ∀ x b, F.π x (lift x b) = b
  smooth : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,D)) ∞
    (fun p : TangentBundle 𝓘(ℝ,D) T =>
      (⟨p.1, (show D from p.2) - lift p.1 (F.π p.1 p.2)⟩ : TangentBundle 𝓘(ℝ,D) T))

namespace PureLift

variable {F} (H : F.PureLift)

def projection (x : T) : D →L[ℝ] D :=
  ((LinearMap.id - (H.lift x).comp (F.π x)).restrictScalars ℝ).toContinuousLinearMap

theorem projection_apply (x : T) (v : D) :
    H.projection x v = v - H.lift x (F.π x v) := rfl

theorem vertical (x : T) (v : D) : F.π x (H.projection x v) = 0 := by
  rw [projection_apply,map_sub,H.right,sub_self]

theorem project_vertical (x : T) (v : D) (hv : F.π x v = 0) :
    H.projection x v = v := by rw [projection_apply,hv,map_zero,sub_zero]

theorem project_horizontal (x : T) (b : B) : H.projection x (H.lift x b) = 0 := by
  rw [projection_apply,H.right,sub_self]

theorem project_I (x : T) (v : D) :
    H.projection x (Complex.I • v) = Complex.I • H.projection x v := by
  rw [projection_apply,projection_apply,map_smul,map_smul,smul_sub]

def verticalForm (α : Subfibrations.TwoForm D T) : Subfibrations.TwoForm D T :=
  fun x => (val α x).compContinuousLinearMap (H.projection x)

theorem verticalForm_apply (α : Subfibrations.TwoForm D T) (x : T) (v w : D) :
    val (H.verticalForm α) x ![v,w] = val α x ![H.projection x v,H.projection x w] :=
  eval_comp (val α x) (H.projection x) v w

open private tangent_section from NonlinearBKNMorphism.Geometry.Correspondence.SmoothProjection

theorem smooth_vertical {α : Subfibrations.TwoForm D T} (hα : SmoothTwo α) :
    SmoothTwo (H.verticalForm α) := by
  intro n p U ho hp t ht
  let R := Fin n → ℝ
  let c := chartAt D (p t)
  have hc : p t ∈ c.source := mem_chart_source _ _
  have cf : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c c.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm c.target := contMDiffOn_chart_symm
  have cg := cf.contMDiffAt (c.open_source.mem_nhds hc)
  have hg := hp.contMDiffAt (ho.mem_nhds ht)
  let K : R → R →L[ℝ] D := fun z =>
    (Global.D D D c (p z)).comp ((H.projection (p z)).comp (Global.D R D p z))
  have hk : ContDiffAt ℝ ∞ K t := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro a
    have h := (hg.contMDiffAt_tangentMap (X := ⟨t,a⟩) (m := ∞) (by simp)).comp t
      (tangent_section a t)
    let v := H.projection (p t) (Global.D R D p t a)
    have h' := (cg.contMDiffAt_tangentMap (X := ⟨p t,v⟩) (m := ∞) (by simp)).comp t
      ((H.smooth _).comp t h)
    apply ContDiffAt.contDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mp
    simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_totalSpace_iff.mp h').2
  have hn := (regularity_plot hα c.open_target ci).1.contDiffAt
    (c.open_target.mem_nhds (c.map_source hc))
  have hv := hn.comp t (contMDiffAt_iff_contDiffAt.mp (cg.comp t hg))
  have hK := (contMDiffAt_iff_contDiffAt.mpr hk).compContinuousLinearMapCLM
    (ι := Fin 2) (F₃ := ℝ)
  apply ContDiffAt.contDiffWithinAt
  apply ((contMDiffAt_iff_contDiffAt.mp hK).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc)] with z hz
  have iv (v : D) : Global.D D D c.symm (c (p z)) (Global.D D D c (p z) v) = v :=
    DFunLike.congr_fun (anchor_at c (p z) hz cf ci) v
  change plot (H.verticalForm α) p z = (plot α c.symm (c (p z))).compContinuousLinearMap (K z)
  apply two_ext
  intro a b
  rw [eval_comp, plot_eval, plot_eval, c.left_inv hz,H.verticalForm_apply]
  simp only [K, ContinuousLinearMap.comp_apply, iv, R]

def splitForm (Ω : Subfibrations.TwoForm (B × V) X) (η : Subfibrations.TwoForm B S) (l : ℝ) :
    Subfibrations.TwoForm D T :=
  H.verticalForm (pullTwo D F.u Ω) + l • pullTwo D (P.f ∘ F.u) η

theorem split_apply (η : Subfibrations.TwoForm B S) (l : ℝ) (x : T) (v w : D) :
    val (H.splitForm Ω η l) x ![v,w] =
      val (pullTwo D F.u Ω) x ![H.projection x v,H.projection x w] +
      l * val η (P.f (F.u x)) ![F.π x v,F.π x w] := by
  change val (H.verticalForm (pullTwo D F.u Ω)) x ![v,w] +
    l * val (pullTwo D (P.f ∘ F.u) η) x ![v,w] = _
  rw [H.verticalForm_apply, val_pull (P.f ∘ F.u), F.projection, F.projection]
  rfl

theorem split_vertical (η : Subfibrations.TwoForm B S) (l : ℝ) (x : T) (v w : D)
    (hv : F.π x v = 0) (hw : F.π x w = 0) :
    val (H.splitForm Ω η l) x ![v,w] = val (pullTwo D F.u Ω) x ![v,w] := by
  rw [split_apply,H.project_vertical x v hv,H.project_vertical x w hw,hv,hw]
  rw [(val η _).map_eq_zero_of_eq ![0,0] (i := 0) (j := 1) rfl (by decide),
    mul_zero,add_zero]

theorem split_horizontal (η : Subfibrations.TwoForm B S) (l : ℝ) (x : T) (b : B) (v : D) :
    val (H.splitForm Ω η l) x ![H.lift x b,v] =
      l * val η (P.f (F.u x)) ![b,F.π x v] := by
  rw [split_apply,H.project_horizontal,H.right]
  rw [(val (pullTwo D F.u Ω) x).map_coord_zero (0 : Fin 2) rfl,zero_add]

include res in
theorem type_vertical :
    TypeEleven (baseComplex D T) (H.verticalForm (pullTwo D F.u Ω)) := by
  intro x
  change ∀ v w : D, val (H.verticalForm (pullTwo D F.u Ω)) x ![Complex.I • v,Complex.I • w] =
    val (H.verticalForm (pullTwo D F.u Ω)) x ![v,w]
  intro v w
  let Z (v : D) : verticalSpace B V P.f (F.u x) :=
    ⟨F.du x (H.projection x v), (F.project _ _).trans (H.vertical _ _)⟩
  have ei (v : D) : F.du x (Complex.I • H.projection x v) = (P.J (F.u x) (Z v)).val :=
    (F.hol x _ (H.vertical x v)).trans (I.vertical _ (Z v))
  rw [verticalForm_apply, verticalForm_apply, project_I, project_I, val_pull, val_pull]
  let M := bilinear (val Ω (F.u x))
  change M (F.du x (Complex.I • H.projection x v))
      (F.du x (Complex.I • H.projection x w)) = M (Z v).val (Z w).val
  rw [ei,ei]
  unfold M
  rw [res,res,(m _).linear_I,(m _).symm (P.J _ _) _,(m _).linear_I,
    star_mul,← (m _).symm,← mul_assoc]
  simp

variable {η : Subfibrations.TwoForm B S}

include res in
/-- The split metric of Lemma 5.23. The vertical block uses the
ambient metric restricted along the actual differential of the immersion. -/
theorem hermitian (hΩ : SmoothTwo Ω)
    (hη : Subfibrations.Hermitian (baseComplex B S) η) {l : ℝ} (hl : 0 < l) :
    Subfibrations.Hermitian (baseComplex D T) (H.splitForm Ω η l) := by
  have ph : PseudoHolomorphic (baseComplex D T) (baseComplex B S) (P.f ∘ F.u) := by
    intro x v
    exact (F.projection x _).symm.trans
      ((map_smul (F.π x) Complex.I (show D from v)).trans
        (congrArg (fun b : B => Complex.I • b) (F.projection x v)))
  refine ⟨SmoothTwo.addScaled (H.smooth_vertical (SmoothTwo.pull F.smooth hΩ))
    (SmoothTwo.pull (P.smooth.comp F.smooth) hη.1) l,
    TypeEleven.addScaled (H.type_vertical res) (TypeEleven.pull ph hη.2.1) l,?_⟩
  rintro ⟨x,v⟩ hv
  let a : D := v
  change 0 < val (H.splitForm Ω η l) x ![a,Complex.I • a]
  rw [split_apply,H.project_I,map_smul]
  by_cases h : F.π x a = 0
  · rw [H.project_vertical x a h,h,smul_zero,
      (val η _).map_eq_zero_of_eq ![0,0] (i := 0) (j := 1) rfl (by decide),
      mul_zero,add_zero]
    exact F.pull_positive res x a h hv
  apply add_pos_of_nonneg_of_pos _ (mul_pos hl (hη.2.2 ⟨_,F.π x a⟩ h))
  by_cases h' : H.projection x a = 0
  · rw [h',smul_zero,
      (val (pullTwo D F.u Ω) x).map_eq_zero_of_eq ![0,0] (i := 0) (j := 1) rfl (by decide)]
  exact (F.pull_positive res x _ (H.vertical x a) h').le

/-- For a metric induced by the ambient fiberwise Kähler metric the
restriction hypothesis is automatic. -/
theorem hermitian_of_induces {A : RealConnection B V P.f} {g : FiberwiseKahlerMetric P}
    (ind : Induces g A (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω) (hη : Subfibrations.Hermitian (baseComplex B S) η)
    {l : ℝ} (hl : 0 < l) :
    Subfibrations.Hermitian (baseComplex D T) (H.splitForm Ω η l) := by
  exact H.hermitian (m := fiberHermitian P g)
    (fun x a b => (ind.restricts x a b).trans (fiberHermitian_im P g x a b).symm)
    hΩ hη hl

end PureLift
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

