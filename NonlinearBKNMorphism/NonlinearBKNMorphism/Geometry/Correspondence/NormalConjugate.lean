import NonlinearBKNMorphism.Geometry.Correspondence.MomentAxis
import NonlinearBKNMorphism.Cohomology.Transgression.NormalPoint

/-!
# The real conjugate energy calculation at an immersed point

In the orthogonal lift of a base vector the vertical component of
the differential is normal. Thus the derivative of a Hamiltonian
in that direction sees just the normal part of its generator.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance conjPointBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance conjPointBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (hm : FiberDomain θ θbar m) (he : Equivariant g m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)



set_option maxHeartbeats 900000

local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)
local notation "φ₀" => fun s b => m.value (kAxis θ θbar s b) ∘ F.u
variable (K : F.OrthogonalLift Ω) (par : m.Parallel R)

include ind in
theorem normal_lift_real (x : T) (a : B) :
    realA (((J₀) x).coeff a) = ((J₀) x).A (K.lift x a) := by
  let J := (J₀) x
  have hp : J.tangent.starProjection (J.A (K.lift x a)) = 0 :=
    K.project_lift (e := verticalModel g) (θ := θ₀) (A := A₀)
      (fun y v w => (ind.restricts y v w).trans (fiberHermitian_im P g y v w).symm)
      (by intro y r v; rw [shifted_unshift]; exact ind.orthogonal y r v) x a
  rw [normal_on_lift (θ := θ) (g := g) hs F x a _ (K.right x a)]
  change J.tangentᗮ.starProjection (J.op.p (K.lift x a)) +
    J.tangentᗮ.starProjection (J.op.q (K.lift x a)) = J.A (K.lift x a)
  rw [← map_add,J.real_part,Submodule.starProjection_orthogonal,sub_apply,
    ContinuousLinearMap.id_apply,hp,sub_zero]

theorem normal_shift_real (x : T) (b : B) :
    realK (((J₀) x).coeff b) = ((J₀) x).tangentᗮ.starProjection
      (fiberCoordinates (verticalModel g (F.u x))
        (θbar (F.u x) (baseBar b) - θ.field (F.u x) b)) := by
  let J := (J₀) x
  let e := (verticalModel g (F.u x))
  obtain ⟨ht,hb⟩ := F.shift_parts (θ₀) (A₀) (verticalModel g) x b
  rw [shifted_anti] at hb
  change J.tangentᗮ.starProjection (TypeParts.anti J.K (J.π (J.lift b))) -
      J.tangentᗮ.starProjection (TypeParts.hol J.K (J.π (J.lift b))) =
    J.tangentᗮ.starProjection (fiberCoordinates e _)
  rw [J.projects,ht,hb,map_sub (fiberCoordinates e),map_sub]
  rfl

theorem normal_shift_rotate (x : T) (a : B) :
    realK (((J₀) x).coeff (Complex.I • a)) = imagK (((J₀) x).coeff a) := by
  let J := (J₀) x
  let N := J.op.projected J.tangent
  change N.b (J.lift (Complex.I • a)) - N.t (J.lift (Complex.I • a)) =
    -(Complex.I • (N.t (J.lift a) + N.b (J.lift a)))
  rw [map_smul,map_smulₛₗ,map_smul,Complex.conj_I,neg_smul,smul_add]
  abel

include hm law ind par in
theorem normal_weight_derivative (x : T) (a b : B) :
    D (B × W) ℝ ((φ₀) (P.f (F.u x)) b) x (K.lift x a) =
      m.value (kBracket R θ θbar (P.f (F.u x)) a b) (F.u x) +
      symp (realA (((J₀) x).coeff a)) (realK (((J₀) x).coeff b)) := by
  let z := F.u x
  let s := P.f z
  let e := verticalModel g z
  let J := (J₀) x
  let f := kAxis θ θbar s b
  let v := F.derivative ((A₀).unshift (I₀) (θ₀)) x (K.lift x a)
  let w := realVertical P z (θbar z (baseBar b) - θ.field z b)
  have hz : P.f z ∈ (chartAt B s).source := mem_chart_source _ _
  have hf : m.Admissible f s := hm.kAxis_admissible R hs _ _
  obtain ⟨hsm,hv⟩ := ((relativeLaw_iff ind).mp law) s f hf z hz
  have he := (par s a f hf z hz).2
  change D (B × V) ℝ (m.value f) z (R.lift z (baseAxis s a s)) = _ at he
  rw [baseAxis,GeneratorAction.chart_inverse_id] at he
  have ha : realA (J.coeff a) = e.toEuclidean v := normal_lift_real hs ind K x a
  have hmem : realA (J.coeff a) ∈ J.tangentᗮ := by
    rw [J.normal_real]
    exact J.tangentᗮ.starProjection_apply_mem _
  have hb : realK (J.coeff b) = J.tangentᗮ.starProjection (e.toEuclidean w) :=
    normal_shift_real hs x b
  have hd : D (B × V) ℝ (m.value f) z v.val =
      symp (realA (J.coeff a)) (realK (J.coeff b)) := by
    rw [hv _ v.property,show f z = w.val by
        unfold f kAxis baseAxis
        rw [GeneratorAction.chart_inverse_id]
        rfl]
    refine (congrArg Neg.neg (swap_two (val Ω z) w.val v.val)).trans ((neg_neg _).trans ?_)
    rw [hb,← normal_symp J.tangent hmem,ha,symp,e.isometric,fiberHermitian_im]
    exact ind.restricts z v w
  have h := mfderiv_comp x (hsm.mdifferentiableAt (by simp)) ((F.smooth _).mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h (K.lift x a)).trans ?_
  have split : F.du x (K.lift x a) = v.val + R.lift z a := by
    unfold v
    rw [F.derivative_val,K.right,shifted_unshift]
    exact (sub_add_cancel _ _).symm
  change D (B × V) ℝ (m.value f) z (F.du x (K.lift x a)) = _
  rw [split]
  refine (map_add (D (B × V) ℝ (m.value f) z) v.val (R.lift z a)).trans ?_
  exact (congrArg₂ (· + ·) hd he).trans (add_comm _ _)

include hm law ind par in
theorem normal_conjugate (x : T) (b : B) :
    let c := ((J₀) x).coeff b
    let s := P.f (F.u x)
    c.conjugateEnergy - c.energy = -2 *
      (D (B × W) ℝ ((φ₀) s (Complex.I • b)) x (K.lift x b) -
       D (B × W) ℝ ((φ₀) s b) x (K.lift x (Complex.I • b))) +
       2 * kCovariant R θ θbar m (F.u x) b (Complex.I • b) := by
  dsimp only
  rw [normal_cross,normal_weight_derivative hs hm law ind K par,
    normal_weight_derivative hs hm law ind K par,normal_shift_rotate hs,
    show realA (((J₀) x).coeff (Complex.I • b)) = imagA (((J₀) x).coeff b) from
      (((J₀) x).normal_real _).trans (((J₀) x).normal_imag b).symm]
  unfold kCovariant
  ring

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
