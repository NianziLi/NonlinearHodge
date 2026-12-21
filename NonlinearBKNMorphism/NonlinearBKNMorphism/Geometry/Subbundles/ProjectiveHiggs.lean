import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveField
import NonlinearBKNMorphism.Geometry.Subbundles.AffineSubbundles

/-!
# The projective Higgs field and its adjoint

An endomorphism acts through the derivative of affine ratio coordinates.
The adjoint acts on the conjugate base tangent. These tensors are defined
on the actual projective bundle and satisfy the projective velocity test.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance actionHiggsBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance actionHiggsRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance actionHiggsT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance actionHiggsSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

open Graphs.ComplexCoordinates Graphs Sections NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open scoped ComplexConjugate

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "Mat" => E →L[ℂ] E
set_option maxHeartbeats 1400000

def projectiveVector (x : D.Space) (M : Mat) : verticalSpace B W₀ D.proj x :=
  ⟨(0,D.actionValue x x M),D.base_deriv x _⟩

/-- Complex-linear action of the endomorphisms on a projective fiber. -/
def act10 (x : D.Space) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    Mat →ₗ[ℂ] D.bundle.T10 x := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  refine
    { toFun := fun M => graph10 D.bundle x (D.projectiveVector x M)
      map_add' := ?_
      map_smul' := ?_ }
  · intro M N
    apply realVertical_injective D.bundle x
    apply Subtype.ext
    change (D.projectiveVector x (M + N)).val =
      vr ((graph10 D.bundle x (D.projectiveVector x M)).val +
        (graph10 D.bundle x (D.projectiveVector x N)).val)
    rw [vr_add]
    change ((0 : B),D.actionValue x x (M + N)) =
      ((0 : B),D.actionValue x x M) + ((0 : B),D.actionValue x x N)
    unfold actionValue
    rw [add_apply,map_add]
    exact Prod.ext (zero_add _).symm rfl
  · intro r M
    apply realVertical_injective D.bundle x
    apply Subtype.ext
    change (D.projectiveVector x (r • M)).val =
      vr (r • (graph10 D.bundle x (D.projectiveVector x M)).val)
    rw [vr_smul]
    change ((0 : B),D.actionValue x x (r • M)) =
      r.re • ((0 : B),D.actionValue x x M) -
        r.im • (-((0 : B),Complex.I • D.actionValue x x M))
    apply Prod.ext
    · simp
    · have h := ((ratio_smooth (D.preferred x) _ (D.frame_index x)).differentiableAt
        (by simp)).hasFDerivAt.restrictScalars ℝ
      change D.actionValue x x (r • M) =
        r.re • D.actionValue x x M - r.im • (-(Complex.I • D.actionValue x x M))
      rw [smul_neg,sub_neg_eq_add,← complex_smul_split]
      unfold actionValue
      rw [h.fderiv,smul_apply]
      exact map_smul (fderiv ℂ (ratioCoord (D.preferred x)) (D.lineFrame x x)) _ _

variable (T : Higgs D.frames)

def actionLinear (s : S) : B →ₗ[ℂ] Mat where
  toFun := T.action s
  map_add' := map_add (T.form _ s)
  map_smul' r b := by
    change T.form _ s (r • b) = r • T.form _ s b
    rw [complex_smul_split r b,map_add,map_smul,map_smul,
      T.type10 _ s (D.frames.mem_baseSet_at s)]
    ext v
    exact (complex_smul_split r (T.action s b v)).symm

def adjointLinear (s : S) : antiSpace B →ₗ[ℂ] Mat where
  toFun a := (T.action s (vr a.val)).adjoint
  map_add' a b := by
    obtain ⟨v,rfl⟩ := baseBar_surjective a
    obtain ⟨w,rfl⟩ := baseBar_surjective b
    rw [← map_add]
    change (D.actionLinear T s (v+w)).adjoint =
      (D.actionLinear T s v).adjoint + (D.actionLinear T s w).adjoint
    rw [map_add,map_add]
  map_smul' r a := by
    obtain ⟨v,rfl⟩ := baseBar_surjective a
    have h : r • baseBar v = baseBar (conj r • v) := by
      rw [map_smulₛₗ,starRingEnd_apply,starRingEnd_apply,star_star]
    rw [h]
    change (D.actionLinear T s (conj r • v)).adjoint = r • (D.actionLinear T s v).adjoint
    rw [map_smul,map_smulₛₗ,starRingEnd_apply,starRingEnd_apply,star_star]

/-- The projectivized (1,0)-tensor. -/
def projectiveHiggs :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    AlmostHiggsField D.bundle := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  refine ⟨fun x => (D.act10 x).comp (D.actionLinear T (D.proj x)),?_⟩
  intro a x ha
  obtain ⟨s,hs,hb,_⟩ := ha
  let F := fun y => D.projectiveVector y (T.action (D.proj y) (a y))
  have h : SmoothTangentAt B W₀ (fun y => (F y).val) x :=
    (D.higgs_real_smooth T (a := a) (x := x) hs hb).1
  refine ⟨h,?_⟩
  have hi := D.bundle.smooth_J F x h
  change SmoothTangentAt B W₀ (fun y => -(D.bundle.J y (F y)).val) x
  unfold SmoothTangentAt
  simp only [map_neg]
  exact hi.neg

/-- The adjoint field on the antiholomorphic base tangent. -/
def projectiveConjugate :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    (x : D.Space) → antiSpace B →ₗ[ℂ] D.bundle.T10 x := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  exact fun x => (D.act10 x).comp (D.adjointLinear T (D.proj x))

theorem projectiveConjugate_smooth :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    SmoothConjugateField D.bundle (D.projectiveConjugate T) := by
  let _ := ProjectiveModel.charts D.rank
  let _ := ProjectiveModel.manifold D.rank
  intro a x ha
  obtain ⟨s,hs,hb,_⟩ := ha
  let b := fun y => vr (a y).val
  let F := fun y => D.projectiveVector y (T.action (D.proj y) (b y)).adjoint
  have h : SmoothTangentAt B W₀ (fun y => (F y).val) x :=
    (D.higgs_real_smooth T (a := b) (x := x) hs hb).2
  refine ⟨h,?_⟩
  have hi := D.bundle.smooth_J F x h
  change SmoothTangentAt B W₀ (fun y => -(D.bundle.J y (F y)).val) x
  unfold SmoothTangentAt
  simp only [map_neg]
  exact hi.neg

theorem projectiveHiggs_val (x : D.Space) (b : B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    realVertical D.bundle x ((D.projectiveHiggs T).field x b) =
      D.projectiveVector x (T.action (D.proj x) b) := rfl

theorem projectiveConjugate_val (x : D.Space) (b : B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    realVertical D.bundle x (D.projectiveConjugate T x (baseBar b)) =
      D.projectiveVector x (T.action (D.proj x) b).adjoint := rfl

/-- The velocity formulation used in the projective degree and slope formulas. -/
theorem affine_acts :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.affine.acts T.action (D.projectiveHiggs T) (D.projectiveConjugate T) := by
  let _ := ProjectiveModel.charts D.rank
  let _ := ProjectiveModel.manifold D.rank
  intro s x hx b
  change D.proj x = s at hx
  subst s
  exact ⟨D.center_velocity x 0 (T.action (D.proj x) b),
    D.center_velocity x 0 (T.action (D.proj x) b).adjoint⟩

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
