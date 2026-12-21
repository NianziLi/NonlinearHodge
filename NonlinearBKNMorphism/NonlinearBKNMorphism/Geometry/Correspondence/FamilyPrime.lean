import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianStability

/-!
# The prime energy identity for a sub-fibration

Compute each real direction of a lift first, then take its orthogonal
normal component. This keeps the tangential correction in the combined
degree and includes arbitrary ramification of multisections.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance famPrimeBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance famPrimeBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance famPrimeBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance famPrimeMeasV : MeasurableSpace V := borel V
local instance famPrimeMeasY : MeasurableSpace Y := borel Y
local instance famPrimeBorelV : BorelSpace V := ⟨rfl⟩
local instance famPrimeBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

open SmoothMorphism Transgression

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {T : Type t} [TopologicalSpace T] [ChartedSpace D T]

set_option maxHeartbeats 900000


variable (F : ImmersedFamily (inducedJ P H) D T)
    (M : HolomorphicLift (inducedJ P H) D T)
    (hs : SmoothConjugateField P θbar) (g : FiberwiseKahlerMetric P)
    {ζ : Subfibrations.TwoForm B S}

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs
local notation "J₀" => F.jet θ₀ H₀ (verticalModel g)
local notation "J₁" => M.jet θ₀ H₀ (verticalModel g)
local notation "W₀" => (fun y => bilinear (Global.val Ω y))

def forgetTangent : HolomorphicLift (inducedJ P H) D T :=
  ⟨F.u,F.smooth,F.π,F.projection⟩

theorem forgetTangent_components (x : T) (v : D) :
    (((forgetTangent F).jet θ₀ H₀ (verticalModel g) x).op.atVector v) =
      ((J₀) x).op.atVector v := by
  let L := forgetTangent F
  let j := L.jet θ₀ H₀ (verticalModel g) x
  let k := (J₀) x
  have e := L.shift_parts θ₀ H₀ (verticalModel g) x v
  have f := F.shift_parts θ₀ H₀ (verticalModel g) x (F.π x v)
  change Components.mk (k.op.p v) (k.op.q v) (TypeParts.hol j.K v) (TypeParts.anti j.K v) =
    Components.mk (k.op.p v) (k.op.q v) (TypeParts.hol k.K (F.π x v)) (TypeParts.anti k.K (F.π x v))
  exact congrArg₂ (Components.mk (k.op.p v) (k.op.q v)) (e.1.trans f.1.symm) (e.2.trans f.2.symm)

theorem lift_components (x : T) (v : D) :
    let z := M.u x
    let c := ((J₁) x).op.atVector v
    let e := fiberCoordinates (verticalModel g z)
    c.t = e (θ.field z (M.π x v)) ∧ c.b = e (θbar z (baseBar (M.π x v))) := by
  have h := M.shift_parts θ₀ H₀ (verticalModel g) x v
  rw [shifted_anti] at h
  exact h

variable (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (corr : BaseCorrection (P := P) H m Ω ζ)
    (hm : FiberDomain θ θbar m) (he : Equivariant g m)

include ind in
theorem lift_horizontal (x : T) (v : D) :
    let r := M.π x v
    let z := M.u x
    let c := ((J₁) x).op.atVector v
    ‖c.p‖ ^ 2 - ‖c.q‖ ^ 2 =
      W₀ z (M.du x v) (M.du x (Complex.I • v)) -
      W₀ z (H.lift z r) (H.lift z (Complex.I • r)) := by
  let e := verticalModel g
  let z := M.u x
  let r := M.π x v
  let j := (J₁) x
  let ι := M.inclusion e x
  have res (y w : M.Space x) :
      W₀ z (ι y) (ι w) = (inner ℂ y w).im := by
    obtain ⟨a,rfl⟩ := (e z).toEuclidean.surjective y
    obtain ⟨b,rfl⟩ := (e z).toEuclidean.surjective w
    rw [M.iota_coord,M.iota_coord,Graphs.Hermitian.Model.isometric,fiberHermitian_im]
    exact ind.restricts _ a b
  have h := horizontal_identity (j.op.p v) (j.op.q v) (H.lift z r)
    (H.lift z (Complex.I • r)) ι (W₀ z) (ind.alternating _) res
    (fun y => ind.orthogonal _ _ ((e z).toEuclidean.symm y))
    (fun y => ind.orthogonal _ _ ((e z).toEuclidean.symm y))
  have split (w : D) : H.lift z (M.π x w) + ι (j.A w) = M.du x w := by
    have eq := M.iota_A θ₀ H₀ e x w
    rw [shifted_unshift] at eq
    exact (congrArg (H.lift z (M.π x w) + ·) eq).trans (add_sub_cancel _ _)
  have rot : Complex.I • (j.op.p v - j.op.q v) = j.A (Complex.I • v) :=
    TypeParts.rotate _ _
  have hr : Complex.I • r = M.π x (Complex.I • v) := (map_smul _ _ _).symm
  rw [j.real_part,rot,hr,split,split,← hr] at h
  exact h

def realMoment (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) (z : X) (r : B) : ℝ :=
  m.value (curvatureAxis H (P.f z) r (Complex.I • r)) z +
     4 * m.value (thetaCommutator θ θbar (P.f z) r) z

include ind corr hm he in
theorem lift_prime (x : T) (v : D) :
    let c := ((J₁) x).op.atVector v
    c.prime - c.doublePrime =
      M.degreeForm Ω ζ x v (Complex.I • v) +
        realMoment H θ θbar m (M.u x) (M.π x v) := by
  let c := ((J₁) x).op.atVector v
  let r := M.π x v
  let z := M.u x
  have h := lift_horizontal (θ := θ) M hs g ind x v
  have hζ := corr z r (Complex.I • r)
  have hb : ‖c.b‖ ^ 2 - ‖c.t‖ ^ 2 = 4 * m.value (thetaCommutator θ θbar (P.f z) r) z := by
    have ht := lift_components (θ := θ) M hs g x v
    rw [show c.b = _ from ht.2,show c.t = _ from ht.1]
    exact (hm.theta_bracket_norm hs he H z r).2
  have hu : M.degreeForm Ω ζ x v (Complex.I • v) =
      W₀ z (M.du x v) (M.du x (Complex.I • v)) -
      Global.val ζ (P.f z) ![r,Complex.I • r] := by
    simp only [HolomorphicLift.degreeForm,LinearMap.sub_apply,LinearMap.compl₁₂_apply,
      LinearMap.restrictScalars_apply,map_smul (M.π x)]
    rfl
  change ‖c.p‖ ^ 2 + ‖c.b‖ ^ 2 - (‖c.q‖ ^ 2 + ‖c.t‖ ^ 2) =
    M.degreeForm Ω ζ x v (Complex.I • v) + realMoment H θ θbar m z r
  rw [hu,realMoment]
  change W₀ z (H.lift z r) (H.lift z (Complex.I • r)) + _ =
    Global.val ζ (P.f z) ![r, Complex.I • r] at hζ
  change ‖c.p‖ ^ 2 - ‖c.q‖ ^ 2 = W₀ z (M.du x v) (M.du x (Complex.I • v)) -
    W₀ z (H.lift z r) (H.lift z (Complex.I • r)) at h
  linarith only [h,hζ,hb]

include ind corr hm he in
/-- Theorem 5.27 before contraction. The tangential norms are the
four signed terms in the degree form. -/
theorem immersed_prime (x : T) (v : D) :
    let c := (((J₀) x).op.atVector v).normal ((J₀) x).tangent
    c.prime - c.doublePrime =
      F.degreeForm θ₀ H₀ (verticalModel g) Ω ζ x v (Complex.I • v) +
        realMoment H θ θbar m (F.u x) (F.π x v) := by
  have h := lift_prime (forgetTangent F) hs g ind corr hm he x v
  dsimp only at h
  rw [forgetTangent_components] at h
  dsimp only
  rw [Components.normal_difference,F.degreeForm_diag]
  erw [h]
  have hu : (forgetTangent F).degreeForm Ω ζ x v (Complex.I • v) =
      W₀ (F.u x) (F.du x v) (F.du x (Complex.I • v)) -
      bilinear (Global.val ζ (P.f (F.u x))) (F.π x v) (Complex.I • F.π x v) := by
    simp only [HolomorphicLift.degreeForm,LinearMap.sub_apply,LinearMap.compl₁₂_apply,
      LinearMap.restrictScalars_apply,map_smul ((forgetTangent F).π x)]
    rfl
  rw [hu,add_right_comm]
  rfl


variable [PreconnectedSpace Y] (q : RelativePair H θ θbar)
    (hd : CurvatureInDomain H m)

include ind corr in
theorem lift_mixed_prime (x : T) (v : D) :
    let c := ((J₁) x).op.atVector v
    c.prime - c.doublePrime =
      M.degreeForm Ω ζ x v (Complex.I • v) +
        q.mixedMoment hm he hd (M.u x) (M.π x v) := by
  dsimp only
  rw [q.mixed_moment]
  exact lift_prime M hs g ind corr hm he x v

include ind corr in
theorem immersed_mixed_prime (x : T) (v : D) :
    let c := (((J₀) x).op.atVector v).normal ((J₀) x).tangent
    c.prime - c.doublePrime =
      F.degreeForm θ₀ H₀ (verticalModel g) Ω ζ x v (Complex.I • v) +
        q.mixedMoment hm he hd (F.u x) (F.π x v) := by
  dsimp only
  rw [q.mixed_moment]
  exact immersed_prime F hs g ind corr hm he x v

end NonlinearBKNMorphism.Graphs.Hamiltonian
