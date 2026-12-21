import NonlinearBKNMorphism.Geometry.Correspondence.FamilyConjugate
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianStability

/-!
# Pointwise identities for sub-fibrations under the separate comoment assumptions

A single base correction works for all sources, including branched
projections. The second identity uses only the parallel comoment. Its
exterior derivative is taken on the source.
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

local instance familyIdBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance familyIdBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance familyIdBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance familyIdMeasV : MeasurableSpace V := borel V
local instance familyIdMeasY : MeasurableSpace Y := borel Y
local instance familyIdBorelV : BorelSpace V := ⟨rfl⟩
local instance familyIdBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

open SmoothMorphism Transgression

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {T : Type t} [TopologicalSpace T] [ChartedSpace D T]

set_option maxHeartbeats 900000


theorem derivative_of_primitive {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {Ξ : Subfibrations.TwoForm E M} {α : M → E →L[ℝ] ℝ}
    (h : PrimitiveOf α Ξ) : derivativeOne α = Ξ := by
  funext s
  let e := chartAt E s
  have hh := PrimitiveOf.extDeriv_plot h
    (p := e.symm) e.open_target contMDiffOn_chart_symm (e s) (e.map_source (mem_chart_source _ _))
  have he (v : E) : Global.D E E e.symm (e s) v = v := by
    have t := anchor_at e _ (mem_chart_source _ _) contMDiffOn_chart contMDiffOn_chart_symm
    have k := DFunLike.congr_fun t v
    rw [anchor,ContinuousLinearMap.comp_apply,center_chart_derivative] at k
    exact k
  refine hh.2.trans ?_
  apply ContinuousAlternatingMap.ext
  intro w
  change Global.val Ξ (e.symm (e s)) (fun i => Global.D E E e.symm (e s) (w i)) = Global.val Ξ s w
  simp only [he,e.left_inv (mem_chart_source _ _)]

namespace AdaptedCoordinates.RealFormData

variable (r : RealFormData P θ)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (hm : r.InDomain m) (hl : RelativeLaw g m) (he : Equivariant g m)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω) (hcurv : CurvatureInDomain H m)
    (hp : m.Parallel H)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ r.conjugate r.smooth
local notation "Q₀" => realMoment H θ r.conjugate m
local notation "e₀" => verticalModel g

include hl ind ho hc hm he in
/-- The two identities of Theorem 5.27 with a common base form.
The second needs the two relatively holomorphic horizontal lifts. -/
theorem family_prime [ConnectedSpace Y] :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ BaseCorrection (P := P) H m Ω ζ ∧
      (∀ (F : ImmersedFamily (inducedJ P H) D T) {n : ℕ}
        (fr : T → Module.Basis (Fin n) ℂ D) (x : T),
        let J := F.jet θ₀ H₀ e₀
        let C := Frame.sampled (fun y => RelativeJet.op (J y)) fr
        let N := Frame.normal C (fun y => RelativeJet.tangent (J y))
        let δ := contraction (fr x) (fun v w => F.degreeForm θ₀ H₀ e₀ Ω ζ x v w)
        (Frame.prime N x - Frame.doublePrime N x =
          δ + ∑ i, Q₀ (F.u x) (F.π x (fr x i))) ∧
        ∀ (a : RelativeLift (RealConnection.quotientPartial P H))
          (d : Lifting (RealConnection.quotientDbar P H)),
        Frame.prime N x - Frame.doublePrime N x =
          δ + ∑ i, (r.relative a d).mixedMoment (r.domain hm) he hcurv (F.u x) (F.π x (fr x i))) ∧
      (∀ (M : HolomorphicLift (inducedJ P H) D T) {n : ℕ}
        (fr : T → Module.Basis (Fin n) ℂ D) (x : T),
        let J := M.jet θ₀ H₀ e₀
        let C := Frame.sampled (fun y => RelativeJet.op (J y)) fr
        let δ := contraction (fr x) (fun v w => M.degreeForm Ω ζ x v w)
        (Frame.prime C x - Frame.doublePrime C x =
          δ + ∑ i, Q₀ (M.u x) (M.π x (fr x i))) ∧
        ∀ (a : RelativeLift (RealConnection.quotientPartial P H))
          (d : Lifting (RealConnection.quotientDbar P H)),
        Frame.prime C x - Frame.doublePrime C x =
          δ + ∑ i, (r.relative a d).mixedMoment (r.domain hm) he hcurv (M.u x) (M.π x (fr x i))) := by
  obtain ⟨ζ,⟨hs,hζ⟩,_⟩ := BaseCorrection.existsUnique ind ho hc hl hcurv
  refine ⟨ζ,⟨hs,hζ,?_,?_⟩,fun η hη => hη.2.1.unique hζ⟩
  · intro F n fr x
    dsimp only
    unfold Frame.prime Frame.doublePrime contraction
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    have h := Finset.sum_congr (show (Finset.univ : Finset (Fin n)) = _ from rfl)
      (fun i _ => immersed_prime F r.smooth g ind hζ (r.domain hm) he x (fr x i))
    refine ⟨h,fun a d => ?_⟩
    simp_rw [RelativePair.mixed_moment]
    rw [← Finset.sum_add_distrib]
    exact h
  · intro M n fr x
    dsimp only
    unfold Frame.prime Frame.doublePrime contraction
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    have h := Finset.sum_congr (show (Finset.univ : Finset (Fin n)) = _ from rfl)
      (fun i _ => lift_prime M r.smooth g ind hζ (r.domain hm) he x (fr x i))
    refine ⟨h,fun a d => ?_⟩
    simp_rw [RelativePair.mixed_moment]
    rw [← Finset.sum_add_distrib]
    exact h

variable [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ T]

include hl in
/-- Theorem 5.34. Neither an inducing form nor a curvature-domain
assumption occurs. No smoothness or compactness is imposed on fibers
of the projection from the source to the base. -/
theorem family_conjugate [PreconnectedSpace Y] :
    let a := GeneratorAction.of_relative (r.relative ha hd) (r.domain hm) hp he
    let α := totalAlpha a.presentation
    (∀ x v, α x v = m.value (kField θ r.conjugate (Global.D (B × V) B P.f x v)) x) ∧
    PrimitiveOf α (derivativeOne α) ∧
    (∀ (F : ImmersedFamily (inducedJ P H) D T),
      let β := a.familyAlpha (D := D) F.u
      PrimitiveOf β (derivativeOne β) ∧
      ∀ {n : ℕ} (fr : T → Module.Basis (Fin n) ℂ D) (x : T),
        let J := F.jet θ₀ H₀ e₀
        let C := Frame.sampled (fun y => RelativeJet.op (J y)) fr
        let Z := fun y => RelativeJet.tangent (J y)
        let N := Frame.normal C Z
        Frame.conjugate N x - Frame.energy N x =
          -2 * contraction (fr x) (fun v w => Global.val (derivativeOne β) x ![v,w]) +
          2 * (∑ i, a.difference (F.u x) (F.π x (fr x i))) - Frame.anomaly C Z x) ∧
    (∀ (M : HolomorphicLift (inducedJ P H) D T),
      let β := a.familyAlpha (D := D) M.u
      PrimitiveOf β (derivativeOne β) ∧
      ∀ {n : ℕ} (fr : T → Module.Basis (Fin n) ℂ D) (x : T),
        let J := M.jet θ₀ H₀ e₀
        let C := Frame.sampled (fun y => RelativeJet.op (J y)) fr
        Frame.conjugate C x - Frame.energy C x =
          -2 * contraction (fr x) (fun v w => Global.val (derivativeOne β) x ![v,w]) +
          2 * (∑ i, a.difference (M.u x) (M.π x (fr x i)))) := by
  let a := GeneratorAction.of_relative (r.relative ha hd) (r.domain hm) hp he
  refine ⟨totalAlpha_moment _ a.action, totalAlpha_primitive _ a.action a.conjugate
    (hl.canonical H),?_,?_⟩
  · intro F
    have h : PrimitiveOf (a.familyAlpha (D := D) F.u)
        (pullTwo D F.u (derivativeOne (totalAlpha a.presentation))) := a.family_primitive hl F.smooth
    dsimp only
    rw [derivative_of_primitive h]
    exact ⟨h, fun fr x => a.immersed_conjugate_trace hl hp F fr x⟩
  · intro M
    have h : PrimitiveOf (a.familyAlpha (D := D) M.u)
        (pullTwo D M.u (derivativeOne (totalAlpha a.presentation))) := a.family_primitive hl M.smooth
    dsimp only
    rw [derivative_of_primitive h]
    refine ⟨h,?_⟩
    intro n fr x
    unfold Frame.conjugate Frame.energy contraction
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => a.lift_conjugate hl hp M x (fr x i))

end AdaptedCoordinates.RealFormData

end NonlinearBKNMorphism.Graphs.Hamiltonian
