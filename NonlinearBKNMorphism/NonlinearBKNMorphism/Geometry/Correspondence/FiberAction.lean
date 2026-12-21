import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicComoment
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# Realization of the comoment on the Higgs generators

The real generator U is half the difference of the two Higgs fields.
Its smoothness follows by comparing the connection with the connection
shifted by the negative conjugate field. A local realization of the
projectable fields near an entire fiber then relates the comoments.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

namespace Hamiltonian

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)

    [FiniteDimensional ℝ B]

open SmoothMorphism Transgression

open Filter
open scoped Topology

open Coupling.Global

open VectorField

/-- The real field attached to a generator, in a constant base direction
in the chart centered at r. -/
def generator (r : S) (a : B) (y : X) : TangentSpace 𝓘(ℝ,B × V) y :=
  (realVertical P y ((c y).ev ((c y).U (baseAxis r a (P.f y))).val)).val

omit [FiniteDimensional ℝ B] in
include hs in
private theorem neg_conjugate : SmoothConjugateField P (-θbar) := by
  intro a x ha
  obtain ⟨h₁,h₂⟩ := hs a x ha
  unfold SmoothComplexAt SmoothTangentAt at *
  constructor
  · change ContMDiffAt _ _ _ (fun y => chartD B V x y
      (-vr (θbar y (a y)).val)) _
    simp only [map_neg]
    exact h₁.neg
  · change ContMDiffAt _ _ _ (fun y => chartD B V x y
      (-vi (θbar y (a y)).val)) _
    simp only [map_neg]
    exact h₂.neg

omit [FiniteDimensional ℝ B] in
private theorem difference (x : X) (b : B) :
    realShift P θ (-θbar) x b = (2 : ℝ) •
      (realVertical P x ((c x).ev ((c x).U b).val)).val := by
  change vr (θ.field x b).val + (-vr (θbar x (baseBar b)).val) = _
  rw [(c x).field b,(c x).conjugate_field b,(c x).adapted b,(c x).conjugate b]
  simp only [map_add,map_neg,Submodule.coe_add,Submodule.coe_neg,vr_add,vr_neg,
    realVertical,two_smul]
  abel

omit [FiniteDimensional ℝ B] in
include hs in
/-- Smoothness of the generator in the actual tangent bundle of X. -/
theorem generator_smooth (r : S) (a : B) (x : X) (hx : P.f x ∈ (chartAt B r).source) :
    ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,generator c r a y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x := by
  let _ := realBaseSmooth B S
  let K := totalConnection P H θ (-θbar) (neg_conjugate hs)
  have h₁ := horizontal_smooth (P := P) (K := K) hx a
  have h₂ := horizontal_smooth (P := P) (K := H) hx a
  have h := h₁.sub_section h₂
  have hd := (contMDiffAt_const (c := (2 : ℝ)⁻¹) (I := 𝓘(ℝ,B × V))
    (x := x) (n := ∞)).smul_section h
  apply hd.congr_of_eventuallyEq
  filter_upwards with y
  let b := baseAxis r a (P.f y)
  change (⟨y,generator c r a y⟩ : TangentBundle 𝓘(ℝ,B × V) X) =
    ⟨y,(2 : ℝ)⁻¹ • (H.lift y b + realShift P θ (-θbar) y b - H.lift y b)⟩
  rw [add_sub_cancel_left,difference c,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

/-- Base coordinates of a tangent vector at a chart center. -/
def axisCoord (s : S) (b : B) : B := D B B (chartAt B s) s b

omit [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℝ B] in
private theorem axis_at (s : S) (b : B) :
    baseAxis s (axisCoord s b) s = b := by
  let _ := realBaseSmooth B S
  have h := anchor_at (chartAt B s) s (mem_chart_source _ _)
    contMDiffOn_chart contMDiffOn_chart_symm
  exact DFunLike.congr_fun h b

/-- Realization of the local Lie action along whole fibers. Only the
real horizontal directions and the subspace k enter the bracket law.
The germs identify the local lifts and real Higgs generators near every
point of that fiber, with no assumption about how potentials vary. -/
structure FiberAction (m : FiberComoment B V P.f) where
  field : (x : X) → L x →ₗ[ℝ] ((y : X) → TangentSpace 𝓘(ℝ,B × V) y)
  horizontal : ∀ x b y, P.f y = P.f x →
    field x (real (c x).A (c x).D b) =ᶠ[𝓝 y]
      horizontalAxis H (P.f x) (axisCoord (P.f x) b)
  higgs : ∀ x b y, P.f y = P.f x →
    field x ((c x).U b).val =ᶠ[𝓝 y] generator c (P.f x) (axisCoord (P.f x) b)
  bracket : ∀ x b z, z ∈ (c x).k → ∀ y, P.f y = P.f x →
    field x ⁅real (c x).A (c x).D b,z⁆ y =
      mlieBracket 𝓘(ℝ,B × V) (field x (real (c x).A (c x).D b)) (field x z) y
  member : ∀ x z, z ∈ (c x).k →
    FiberComoment.along P.f (field x z) (P.f x) ∈ m.space (P.f x)
  comoment : ∀ x z (hz : z ∈ (c x).k),
    (c x).comoment ⟨z,(c x).inclusion hz⟩ = m.μ x ⟨_,member x z hz⟩

namespace FiberAction
variable {c} {m : FiberComoment B V P.f} (ρ : FiberAction c m)

omit [FiniteDimensional ℝ B] in
include ρ in
theorem along_generator (x : X) (r : S) (a : B) :
    FiberComoment.along P.f (generator c r a) (P.f x) =
      FiberComoment.along P.f (ρ.field x ((c x).U (baseAxis r a (P.f x))).val) (P.f x) := by
  funext y
  let b := baseAxis r a (P.f x)
  have e := (ρ.higgs x b y.val y.property).eq_of_nhds
  change generator c r a y.val = ρ.field x ((c x).U b).val y.val
  rw [e]
  unfold generator
  rw [y.property,axis_at]

include ρ in
theorem obs_generator (x : X) (r : S) (a : B) :
    obs c x (baseAxis r a (P.f x)) = m.value (generator c r a) x := by
  let t := (c x).U (baseAxis r a (P.f x))
  have h : FiberComoment.along P.f (generator c r a) (P.f x) ∈ m.space (P.f x) := by
    rw [ρ.along_generator]
    exact ρ.member x t.val t.property
  rw [FiberComoment.value_eq _ _ h,obs_eq,(c x).mu_on _ ((c x).inclusion t.property),
    ρ.comoment x _ t.property]
  exact congrArg (m.μ x) (Subtype.ext (ρ.along_generator x r a).symm)

omit [FiniteDimensional ℝ B] in
include ρ hs in
theorem admissible (r : S) (a : B) : m.Admissible (generator c r a) r := by
  intro x hx
  refine ⟨generator_smooth c hs r a x hx,?_⟩
  rw [ρ.along_generator]
  exact ρ.member x _ ((c x).U _).property

include ρ in
theorem baseObs_generator (s : S) (t : B) :
    (fun y => baseObs c (chartAt B s) s y t) = m.value (generator c s (axisCoord s t)) := by
  funext y
  exact ρ.obs_generator y s (axisCoord s t)

omit [FiniteDimensional ℝ B] in
include ρ in
theorem obs_bracket (x : X) (r t : B) :
    m.value (mlieBracket 𝓘(ℝ,B × V)
      (horizontalAxis H (P.f x) (axisCoord (P.f x) r))
      (generator c (P.f x) (axisCoord (P.f x) t))) x =
      (c x).μ ⁅real (c x).A (c x).D r, ((c x).U t).val⁆ := by
  let z := ⁅real (c x).A (c x).D r, ((c x).U t).val⁆
  let Y := mlieBracket 𝓘(ℝ,B × V)
    (horizontalAxis H (P.f x) (axisCoord (P.f x) r))
    (generator c (P.f x) (axisCoord (P.f x) t))
  have eq : FiberComoment.along P.f (ρ.field x z) (P.f x) =
      FiberComoment.along P.f Y (P.f x) := by
    funext y
    have e := ρ.bracket x r _ ((c x).U t).property y.val y.property
    exact e.trans ((ρ.horizontal x r _ y.property).mlieBracket_vectorField_eq
      (ρ.higgs x t _ y.property))
  have hz := (c x).parallel r _ ((c x).U t).property
  have hy : FiberComoment.along P.f Y (P.f x) ∈ m.space (P.f x) := by
    rw [← eq]
    exact ρ.member x z hz
  rw [FiberComoment.value_eq _ _ hy,(c x).mu_on z ((c x).inclusion hz),ρ.comoment x z hz]
  exact congrArg (m.μ x) (Subtype.ext eq.symm)

variable {Ω : Subfibrations.TwoForm (B × V) X}
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)
    (ind : Bochner.Induces g H (fun x => bilinear (Global.val Ω x)))

include ρ hs law in
theorem regular (s : S) (x : X) (hx : P.f x ∈ (chartAt B s).source) :
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) ∞ (baseObs c (chartAt B s) s) x := by
  let e := Module.finBasis ℝ B
  let I := Fin (Module.finrank ℝ B)
  let T : (B →L[ℝ] ℝ) →ₗ[ℝ] (I → ℝ) := {
    toFun := fun u i => u (e i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hin : Function.Injective T := by
    intro u v he
    have h : u.toLinearMap = v.toLinearMap := e.ext fun i => congrFun he i
    exact ContinuousLinearMap.ext fun a => DFunLike.congr_fun h a
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  let u := baseObs c (chartAt B s) s
  have ht : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,I → ℝ) ∞ (T ∘ u) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    change ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ (fun y => baseObs c (chartAt B s) s y (e i)) x
    rw [ρ.baseObs_generator]
    exact (law _ _ (ρ.admissible hs s (axisCoord s (e i))) x hx).1
  have eq : L.toContinuousLinearMap ∘ (T ∘ u) = u := by
    funext y
    exact DFunLike.congr_fun hL (u y)
  change ContMDiffAt _ _ _ u x
  rw [← eq]
  exact (L.toContinuousLinearMap.contDiff.contMDiff _).comp x ht

include ρ hs law in
theorem derivative (x : X) (t : B) (v : RealT B V x) :
    mvfderiv 𝓘(ℝ,B × V) (baseObs c (chartAt B (P.f x)) (P.f x)) x v t =
      D (B × V) ℝ (m.value (generator c (P.f x) (axisCoord (P.f x) t))) x v := by
  let T := ContinuousLinearMap.apply ℝ ℝ t
  let u := baseObs c (chartAt B (P.f x)) (P.f x)
  have hu := (ρ.regular hs law (P.f x) x (mem_chart_source _ _)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x (T.differentiableAt (x := u x)).mdifferentiableAt hu
  rw [mfderiv_eq_fderiv,T.fderiv] at hd
  rw [← ρ.baseObs_generator]
  exact (DFunLike.congr_fun hd v).symm

include ρ hs law par ind in
/-- The two equations for the comoment in a normalized chart are
consequences of the vertical Hamiltonian law and parallelism of the
fiberwise comoment on actual vector fields. -/
theorem localParallel (x : X) : LocalParallel c x := by
  let _ := realBaseSmooth B S
  let s := P.f x
  have hx : P.f x ∈ (chartAt B s).source := mem_chart_source _ _
  refine ⟨chartAt B s,hx,contMDiffOn_chart,contMDiffOn_chart_symm,?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro t
    change obs c x (baseAxis s (axisCoord s t) s) = obs c x t
    rw [axis_at]
  · exact (ρ.regular hs law s x hx).of_le (by simp)
  · intro z t
    rw [ρ.derivative hs law]
    have h := (law s _ (ρ.admissible hs s (axisCoord s t)) x hx).2 z.val z.property
    have eq := swap_two (Global.val (A := B × V) Ω x)
      (generator c s (axisCoord s t) x) z.val
    rw [eq,neg_neg] at h
    refine h.trans ?_
    have he : generator c s (axisCoord s t) x =
        (realVertical P x ((c x).ev ((c x).U t).val)).val := by
      unfold generator
      rw [axis_at]
    rw [he]
    exact ind.restricts x z _
  · intro r t
    rw [ρ.derivative hs law]
    have h := (par s (axisCoord s r) _ (ρ.admissible hs s (axisCoord s t)) x hx).2
    have he : horizontalAxis H s (axisCoord s r) x = H.lift x r := by
      unfold horizontalAxis
      rw [axis_at]
    rw [he] at h
    exact h.trans (ρ.obs_bracket x r t)

end FiberAction

end Hamiltonian
end NonlinearBKNMorphism.Graphs
