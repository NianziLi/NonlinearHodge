import NonlinearBKNMorphism.Geometry.Subfibrations.SplitTrace
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitCorrection

/-!
# Orthogonal horizontal block of an immersed family

The inverse of a real bilinear system gives the lift orthogonal to
the vertical tangent for the pullback of the ambient two-form. This
lift depends on neither a Higgs tensor nor a choice of coordinates.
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


open Graphs.LocalMetric

variable {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily I D T}

def pullForm (F : ImmersedFamily I D T) (Ω : Subfibrations.TwoForm (B × V) X)
    (x : T) : LinearMap.BilinForm ℝ D :=
  bilinear (val (pullTwo D F.u Ω) x)

omit [IsScalarTower ℝ ℂ D] in
theorem pullForm_apply (x : T) (v w : D) :
    F.pullForm Ω x v w = bilinear (val Ω (F.u x)) (F.du x v) (F.du x w) :=
  val_pull F.u Ω x v w

omit [IsScalarTower ℝ ℂ D] in
theorem pullForm_skew (x : T) (v w : D) :
    F.pullForm Ω x v w = -F.pullForm Ω x w v :=
  swap_two (val (pullTwo D F.u Ω) x) v w

/-- The connection for the restricted symplectic form. Its lift
is real linear, and need not preserve the complex structure. -/
structure OrthogonalLift (F : ImmersedFamily I D T) (Ω : Subfibrations.TwoForm (B × V) X) where
  lift : T → B →L[ℝ] D
  right : ∀ x b, F.π x (lift x b) = b
  orth : ∀ x b v, F.π x v = 0 → F.pullForm Ω x (lift x b) v = 0

section Construction
variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
    {H : F.PureLift} {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hG : Subfibrations.Hermitian (baseComplex D T) (H.splitForm Ω η l))

local instance : IsManifold 𝓘(ℝ,D) ∞ T := Graphs.realBaseSmooth D T
local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D

namespace PureLift

def system (H : F.PureLift) (Ω : Subfibrations.TwoForm (B × V) X)
    (η : Subfibrations.TwoForm B S) (x : T) : LinearMap.BilinForm ℝ D :=
  (F.pullForm Ω x).compl₁₂ LinearMap.id (H.projection x).toLinearMap +
    (bilinear (val η (P.f (F.u x)))).compl₁₂
      ((F.π x).restrictScalars ℝ) ((F.π x).restrictScalars ℝ)

theorem system_apply (x : T) (v w : D) :
    H.system Ω η x v w = F.pullForm Ω x v (H.projection x w) +
      bilinear (val η (P.f (F.u x))) (F.π x v) (F.π x w) := rfl

include hη in
theorem projection_of_system (x : T) (v : D) (b : B)
    (h : ∀ w, H.system Ω η x v w =
      bilinear (val η (P.f (F.u x))) b (F.π x w)) :
    F.π x v = b := by
  have he (c : B) := h (H.lift x c)
  simp only [system_apply,project_horizontal,map_zero,zero_add,right] at he
  apply sub_eq_zero.mp
  by_contra hn
  have hp : 0 < bilinear (val η (P.f (F.u x))) (F.π x v - b)
      (Complex.I • (F.π x v - b)) := hη.2.2 ⟨P.f (F.u x),F.π x v - b⟩ hn
  rw [map_sub, LinearMap.sub_apply,he,sub_self] at hp
  exact hp.false

include hη hG in
theorem system_nondegenerate (x : T) (v : D) (hv : ∀ w, H.system Ω η x v w = 0) :
    v = 0 := by
  have he : F.π x v = 0 := projection_of_system hη x v 0
    (H := H) (Ω := Ω) (fun w => by rw [hv,map_zero,LinearMap.zero_apply])
  by_contra hn
  have hp : 0 < val (H.splitForm Ω η l) x ![v,Complex.I • v] := hG.2.2 ⟨x,v⟩ hn
  have ei : F.π x (Complex.I • v) = 0 := by rw [map_smul,he,smul_zero]
  have hr := hv (Complex.I • v)
  rw [system_apply, H.project_vertical x _ ei,ei,map_zero,add_zero] at hr
  rw [H.split_vertical η l x _ _ he ei] at hp
  exact hp.ne' hr

include hη hG in
theorem exists_orthogonalLift : Nonempty (F.OrthogonalLift Ω) := by
  have hs (x : T) : Function.Surjective (H.system Ω η x) := by
    have dim : Module.finrank ℝ D = Module.finrank ℝ (D →ₗ[ℝ] ℝ) :=
      by simp
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    exact (injective_iff_map_eq_zero _).mpr (fun v hv =>
      system_nondegenerate hη hG x v (fun w => LinearMap.congr_fun hv w))
  let R (x : T) := ((H.system Ω η x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hs x))).choose
  let q (x : T) := (bilinear (val η (P.f (F.u x)))).compl₁₂ LinearMap.id
    ((F.π x).restrictScalars ℝ)
  let L (x : T) := ((R x).comp (q x)).toContinuousLinearMap
  have he (x : T) (b : B) (w : D) : H.system Ω η x (L x b) w =
      bilinear (val η (P.f (F.u x))) b (F.π x w) :=
    LinearMap.congr_fun (LinearMap.congr_fun
      ((H.system Ω η x).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (hs x))).choose_spec (q x b)) w
  refine ⟨L,fun x b => projection_of_system hη x _ b (he x b),?_⟩
  intro x b v hv
  have h := he x b v
  rw [system_apply, H.project_vertical x _ hv,hv,map_zero,map_zero,add_zero] at h
  exact h

end PureLift

variable (L : F.OrthogonalLift Ω)

theorem OrthogonalLift.system_eq (x : T) (b : B) (w : D) :
    H.system Ω η x (L.lift x b) w =
      bilinear (val η (P.f (F.u x))) b (F.π x w) := by
  rw [PureLift.system_apply,L.orth _ _ _ (H.vertical _ _),L.right,zero_add]

include hη hG in
theorem OrthogonalLift.unique (M : F.OrthogonalLift Ω) : L = M := by
  have he : L.lift = M.lift := by
    funext x
    ext b : 1
    apply sub_eq_zero.mp
    apply PureLift.system_nondegenerate hη hG
    intro w
    rw [map_sub,LinearMap.sub_apply,L.system_eq,M.system_eq,sub_self]
  cases L
  cases M
  congr

end Construction

namespace OrthogonalLift

variable (L : F.OrthogonalLift Ω) (ζ : Subfibrations.TwoForm B S)

def block (x : T) : LinearMap.BilinForm ℝ B :=
  (F.pullForm Ω x).compl₁₂ (L.lift x).toLinearMap (L.lift x).toLinearMap -
    bilinear (val ζ (P.f (F.u x)))

omit [IsScalarTower ℝ ℂ D] in
theorem block_apply (x : T) (b c : B) :
    L.block ζ x b c = F.pullForm Ω x (L.lift x b) (L.lift x c) -
      bilinear (val ζ (P.f (F.u x))) b c := rfl

omit [IsScalarTower ℝ ℂ D] in
theorem block_skew (x : T) (b c : B) : L.block ζ x b c = -L.block ζ x c b := by
  rw [block_apply,block_apply,pullForm_skew,
    show bilinear (val ζ (P.f (F.u x))) b c = -bilinear (val ζ (P.f (F.u x))) c b from
      swap_two _ _ _]
  abel

variable {θ : HiggsTensor P} {A : Horizontal P}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    {e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x)}
    (res : ∀ x (v w : verticalSpace B V P.f x),
      bilinear (val Ω x) v.val w.val = ((m x).form v w).im)
    (orth : ∀ x r (v : verticalSpace B V P.f x),
      bilinear (val Ω x) ((A.unshift I θ).lift x r) v.val = 0)

local notation "J₀" => F.jet θ A e

include res orth

theorem vertical_pair (x : T) (v w : D) (hw : F.π x w = 0) :
    SplitCorrection.pair ((J₀) x).A ((J₀) x).tangent v w = F.pullForm Ω x v w := by
  let J := (J₀) x
  have hm : J.A w ∈ J.tangent := (J.tangent_iff _).mpr ⟨w,hw,rfl⟩
  have he := tangential_hamiltonian J.tangent (J.A v) (J.A w)
  rw [Submodule.starProjection_eq_self_iff.mpr hm] at he
  rw [SplitCorrection.pair_apply,Submodule.starProjection_eq_self_iff.mpr hm, ← he]
  simp only [J,jet,LinearMap.comp_apply, LinearEquiv.coe_coe,symp,Graphs.Hermitian.Model.isometric]
  rw [← res,F.derivative_val,F.pullForm_apply]
  erw [map_sub (bilinear (val Ω (F.u x))) (F.du x v) ((A.unshift I θ).lift (F.u x) (F.π x v)),
    LinearMap.sub_apply,orth,
    sub_zero,F.vertical_val _ _ _ hw]
  rfl

theorem project_lift (x : T) (b : B) :
    ((J₀) x).tangent.starProjection (((J₀) x).A (L.lift x b)) = 0 := by
  let J := (J₀) x
  let p := J.tangent.starProjection (J.A (L.lift x b))
  have hm : Complex.I • p ∈ J.tangent :=
    J.tangent.smul_mem _ (J.tangent.starProjection_apply_mem _)
  obtain ⟨w,hw,h⟩ := (J.tangent_iff _).mp hm
  have hz := vertical_pair (e := e) res orth x (L.lift x b) w hw
  rw [L.orth x b w hw, SplitCorrection.pair_apply, h, Submodule.starProjection_eq_self_iff.mpr hm,
    symp_I] at hz
  have hs : ‖p‖ ^ 2 = 0 := (inner_self_eq_norm_sq (𝕜 := ℂ) p).symm.trans hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)

theorem horizontal_pair (x : T) (v w : D) :
    F.pullForm Ω x v w - SplitCorrection.pair ((J₀) x).A ((J₀) x).tangent v w =
      F.pullForm Ω x (L.lift x (F.π x v)) (L.lift x (F.π x w)) := by
  have hw : F.π x (w - L.lift x (F.π x w)) = 0 := by rw [map_sub,L.right,sub_self]
  have hv : F.π x (v - L.lift x (F.π x v)) = 0 := by rw [map_sub,L.right,sub_self]
  have h := vertical_pair (e := e) res orth x v _ hw
  have h₁ := L.orth x (F.π x w) _ hv
  rw [map_sub, pullForm_skew x _ v, pullForm_skew x (L.lift x (F.π x w)) (L.lift x (F.π x v))] at h₁
  rw [map_sub,map_sub,SplitCorrection.pair_apply _ _ v (L.lift x _),
    project_lift L res orth,show symp (((J₀) x).tangent.starProjection (((J₀) x).A v)) 0 = 0
      by simp [symp],sub_zero] at h
  rw [h]
  linarith

theorem degreeForm_diag (x : T) (v : D) :
    F.degreeForm θ A e Ω ζ x v (Complex.I • v) =
      L.block ζ x (F.π x v) (Complex.I • F.π x v) +
      (‖((J₀) x).tangent.starProjection (((J₀) x).op.t v)‖ ^ 2 -
        ‖((J₀) x).tangent.starProjection (((J₀) x).op.b v)‖ ^ 2) := by
  have he := L.horizontal_pair (e := e) res orth x v (Complex.I • v)
  rw [map_smul (F.π x),← SplitCorrection.difference,F.pullForm_apply] at he
  rw [F.degreeForm_diag,block_apply,← he]
  unfold Components.correction
  simp only [Frame.Operators.atVector,RelativeJet.op]
  ring

theorem density_eq {a : ℕ} (f : T → Module.Basis (Fin a) ℂ D) (x : T) :
    F.density f θ A e (fun y => bilinear (val Ω y)) (fun s => bilinear (val ζ s)) x =
      (∑ i, L.block ζ x (F.π x (f x i)) (Complex.I • F.π x (f x i))) +
        F.thetaTrace θ A e f x := by
  rw [thetaTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (F.degreeForm_diag θ A e Ω ζ x (f x i)).symm.trans (L.degreeForm_diag ζ res orth x _)

end OrthogonalLift

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
