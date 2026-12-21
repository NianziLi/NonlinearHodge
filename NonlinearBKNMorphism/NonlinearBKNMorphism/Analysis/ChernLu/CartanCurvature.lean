import NonlinearBKNMorphism.Analysis.ChernLu.CartanAdjoint
import NonlinearBKNMorphism.Analysis.ChernLu.CartanPlane
import NonlinearBKNMorphism.Analysis.ChernLu.OrbitFields
import Batteries.Tactic.OpenPrivate

/-!
# The holomorphic sectional curvature at the identity coset

Compare the Gram matrix of fundamental holomorphic vector fields in
the metric normal frame and in a moving isometric translate of the
tangent space at the identity. The two computations of the complex
second variation identify the metric curvature with the Lie bracket
formula, with the normalization used by the Chern–Lu estimate.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit

open Filter Bochner Schwarz Coupling.Global Coupling.Associated NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff InnerProductSpace
open private Isometry.second_eq from NonlinearBKNMorphism.Analysis.ChernLu.IsometricCurvature

attribute [local instance high] InnerProductSpace.complexToReal

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η) (ho : P.Holomorphic)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η)

local notation "B" => Y.model
local notation "V" => Model Y.model
local notation "o" => P.π 1
local notation "c" => chartAt Y.model (P.π 1)
local notation "U" => unitary η hη (P.π 1)
local notation "F" => canonicalFiber η hη
local notation "Q" => FiberFrame.Q (canonicalFiber η hη) (P.π 1)

local instance : IsManifold 𝓘(ℝ,B) ∞ Y.carrier := Graphs.realBaseSmooth _ _
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ Y.model

def projection : E →L[ℝ] V := ((U).toContinuousLinearMap.restrictScalars ℝ).comp (D E B P.π 1)

omit [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E] in
theorem projection_form (a b : E) :
    ⟪Complex.I • P.projection hη a,P.projection hη b⟫_ℝ =
      val η (o) ![D E B P.π 1 a,D E B P.π 1 b] := by
  rw [real_inner_eq_re_inner ℂ,inner_smul_left,Complex.conj_I,RCLike.re_to_complex,
    neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,Kahler.unitary_im η hη]
  rfl

include hd in
theorem projection_closed : CartanPair.Closed G (P.projection hη) := by
  intro a b d
  rw [P.projection_form hη,P.projection_form hη,P.projection_form hη,
    Semisimple.bracket_apply,Semisimple.bracket_apply,Semisimple.bracket_apply]
  exact closed_cocycle η hη.1 hd P.π P.smooth P.invariant a b d

variable (A : CartanPair G (P.projection hη))

def planeMap (z : V) : B := c (P.π (A.path z))

theorem planeMap_zero : P.planeMap hη A 0 = c o := by
  rw [planeMap,A.path_zero]

theorem planeMap_smooth : ContDiffAt ℝ 2 (P.planeMap hη A) 0 := by
  have hh : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (c) (P.π (A.path 0)) := by
    rw [A.path_zero]
    exact (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ,B)) (x := o)).contMDiffAt
      ((c).open_source.mem_nhds (mem_chart_source _ _))
  exact (contMDiffAt_iff_contDiffAt.mp
    (hh.comp 0 ((P.smooth _).comp 0 A.path_smooth))).of_le (by simp)

theorem planeMap_deriv (u : V) :
    fderiv ℝ (P.planeMap hη A) 0 u = -(U).symm u := by
  have hp := P.smooth.mdifferentiable (by simp) 1
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ,B)) (o)).mdifferentiableAt
    (mem_chart_source _ _)
  have he : D E B ((c) ∘ P.π) 1 (A.i u) = D E B P.π 1 (A.i u) :=
    (DFunLike.congr_fun (mfderiv_comp 1 hc hp) (A.i u)).trans (chart_self (o) _)
  have hr : U (D E B P.π 1 (A.i u)) = u := A.right u
  exact (A.path_deriv (hc.comp 1 hp) u).trans (congrArg Neg.neg
    (he.trans ((U).eq_symm_apply.mpr hr)))

def column (v : V) (z : B) : V := Q (U z) (U (P.field (A.i v) z))

include ho in
theorem column_hol (v : V) : ContDiffAt ℂ 2 (P.column hη A v) (c o) := by
  have hQ : ContDiffAt ℂ 2 (Q) (U (c o)) := (F).hol _
  exact (hQ.comp (c o) (f := U) (U).contDiff.contDiffAt).clm_apply
    ((U).contDiff.contDiffAt.comp _ (P.field_hol ho _))

theorem column_eq (v : V) (y : Y.carrier) (hy : y ∈ (c).source) :
    P.column hη A v (c y) = tangentChange η hη (Q) (o) y (P.generator (A.i v) y) := by
  rw [column,P.field_eq _ _ hy]
  rfl

theorem column_zero (v : V) : P.column hη A v (c o) = v := by
  rw [column,P.field_eq _ _ (mem_chart_source _ _),chartD_center,P.generator_center,
    show U (c o) = position η hη (o) (o) from rfl,(F).center]
  exact A.right v

omit [FiniteDimensional ℝ E] in
include ho in
theorem generator_inner (v w : E) (g : G) :
    ⟪unitary η hη (P.π g) (P.generator v (P.π g)),
      unitary η hη (P.π g) (P.generator w (P.π g))⟫_ℂ =
      ⟪P.projection hη (adjoint E g⁻¹ v),P.projection hη (adjoint E g⁻¹ w)⟫_ℂ := by
  have h := P.translate_inner ho hη g (o) (D E B P.π 1 (adjoint E g⁻¹ v))
    (D E B P.π 1 (adjoint E g⁻¹ w))
  rw [P.translate_project,mul_one] at h
  rw [P.generator_project,P.generator_project]
  exact h

def pairing (v w z : V) : ℂ :=
  let x := P.planeMap hη A z
  ⟪(F).G (o) (U x) (P.column hη A v x),P.column hη A w x⟫_ℂ

include ho in
theorem pairing_eq (v w : V) :
    P.pairing hη A v w =ᶠ[𝓝 0] fun z =>
      ⟪P.projection hη (A.transported v z),P.projection hη (A.transported w z)⟫_ℂ := by
  have ht : Tendsto (P.π ∘ A.path) (𝓝 0) (𝓝 (o)) := by
    have h := ((P.smooth _).comp 0 A.path_smooth).continuousAt.tendsto
    rw [Function.comp_apply,A.path_zero] at h
    exact h
  filter_upwards [ht.eventually ((c).open_source.mem_nhds (mem_chart_source _ _)),
    ht.eventually ((F).gram (o))] with z hz hh
  change P.π (A.path z) ∈ (c).source at hz
  dsimp only [pairing,planeMap]
  rw [P.column_eq hη A v _ hz,P.column_eq hη A w _ hz]
  exact (hh (P.generator (A.i v) (P.π (A.path z))) (P.generator (A.i w) (P.π (A.path z)))).trans
    (P.generator_inner ho hη (A.i v) (A.i w) (A.path z))

set_option maxHeartbeats 650000 in
include ho in
theorem cartan_curvature (v : V) :
    2 * (Kahler.rawTensor η hη hd (o)).K v v =
      2 * (A.tensor (P.projection_closed hη hd)).K v v := by
  have hp (v w : V) : fderiv ℝ (P.pairing hη A v w) 0 = 0 :=
    (P.pairing_eq ho hη A v w).fderiv_eq.trans (A.gram_deriv v w)
  have hG : NormalAt ((F).G (o)) (U (c o)) := (F).normal (o)
  have hl := cartanPlane (U) hG (P.column_hol ho hη A) (P.column_zero hη A)
    (P.planeMap_smooth hη A) (P.planeMap_zero hη A) (P.planeMap_deriv hη A) hp v
  let f := fun z => (P.pairing hη A v v z).re
  let g := fun z => (⟪P.projection hη (A.transported v z),P.projection hη (A.transported v z)⟫_ℂ).re
  have he : f =ᶠ[𝓝 0] g := (P.pairing_eq ho hη A v v).mono fun z hz => congrArg Complex.re hz
  have heq : (second f 0 v + second f 0 (Complex.I • v)) / 2 =
      FiberFrame.curvature η hη (F) (o) v v := hl
  rw [← curvature_identity η hη hd,← heq,Isometry.second_eq he,Isometry.second_eq he]
  exact A.norm_plane (P.projection_closed hη hd) v

end NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit
