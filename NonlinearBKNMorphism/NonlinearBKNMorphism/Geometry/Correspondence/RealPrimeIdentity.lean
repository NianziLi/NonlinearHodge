import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCriteria
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-!
# The real prime identity without parallelism

Only the curvature of the real connection and the bracket of the
two real generators enter the comoment. The correction is smooth.
Closedness of the correction would require additional hypotheses.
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

universe u v w z l k p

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

local instance realPrimeBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance realPrimeBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance realPrimeBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance realPrimeMeasV : MeasurableSpace V := borel V
local instance realPrimeMeasY : MeasurableSpace Y := borel Y
local instance realPrimeBorelV : BorelSpace V := ⟨rfl⟩
local instance realPrimeBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

open SmoothMorphism Transgression

local notation "IX" => 𝓘(ℝ,B × V)

def thetaCommutator (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (s : S) (a : B) := mlieBracket IX (realGenerator θ θbar s a)
      (realGenerator θ θbar s (-(Complex.I • a)))

omit [T2Space S] [SecondCountableTopology S] in
private theorem center_axis' (s : S) (a : B) : baseAxis s a s = a := by
  have h := GeometricData.center_axis s a
  rw [show axisCoord s a = a from
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) a] at h
  exact h

theorem BaseCorrection.existsUnique [ConnectedSpace Y]
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω) (hl : RelativeLaw g m)
    (hd : CurvatureInDomain H m) :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ BaseCorrection (P := P) H m Ω ζ := by
  have orth : ∀ x a v, D (B × V) B P.f x v = 0 → Global.val Ω x ![H.lift x a,v] = 0 :=
    fun x a v hv => ind.orthogonal x a ⟨v,hv⟩
  obtain ⟨ζ,⟨hs,hζ⟩,_⟩ := bundle_minimal_of_comoment hd.represents
    ((relativeLaw_iff ind).mp hl) ho hc orth
  have h : BaseCorrection (P := P) H m Ω ζ := by
    intro x a b
    have e := (hd.represents (P.f x) a b x (mem_chart_source B (P.f x))).2
    rw [coefficients,eval_comp] at e
    change hd.form x ![baseAxis (P.f x) a (P.f x),baseAxis (P.f x) b (P.f x)] = _ at e
    rw [center_axis',center_axis'] at e
    rw [← e]
    exact hζ x a b
  exact ⟨ζ,⟨hs,h⟩,fun η he => he.2.unique h⟩

namespace FiberDomain
variable (hD : FiberDomain θ θbar m)
    (hs : SmoothConjugateField P θbar) (he : Equivariant g m)

include hD hs he in
theorem theta_bracket_norm (H : RealConnection B V P.f) (x : X) (a : B) :
    let e := fiberCoordinates (verticalModel g x)
    let Z := thetaCommutator θ θbar (P.f x) a
    FiberComoment.along P.f Z (P.f x) ∈ m.space (P.f x) ∧
      ‖e (θbar x (baseBar a))‖ ^ 2 - ‖e (θ.field x a)‖ ^ 2 = 4 * m.value Z x := by
  let s := P.f x
  let T := realGenerator θ θbar s
  let b := -(Complex.I • a)
  have h (u : B) := hD.admissible H hs s u
  have hx : P.f x ∈ (chartAt B s).source := mem_chart_source B s
  obtain ⟨hz,hμ⟩ := he s (T a) (h a) (T b) (h b) x hx
  refine ⟨hz,?_⟩
  have ht (u : B) : fiberValue m (T u) x ((h u) x hx).2 =
      realVertical P x (Hamiltonian.intrinsic θ θbar x u) := by
    apply Subtype.ext
    change (realVertical P x (Hamiltonian.intrinsic θ θbar x (baseAxis s u s))).val = _
    rw [center_axis']
  rw [ht,ht] at hμ
  let E := verticalModel g x
  let e := fiberCoordinates E
  let X₀ := Hamiltonian.intrinsic θ θbar x a
  let Y₀ := Hamiltonian.intrinsic θ θbar x b
  have hy : Y₀ = -Hamiltonian.intrinsic θ θbar x (Complex.I • a) := by
    simp only [Y₀,b,Hamiltonian.intrinsic,map_neg,neg_sub_neg]
    rw [← neg_sub,smul_neg]
  have ht₀ : θ.field x a = X₀ + Complex.I • Y₀ := by
    rw [hy,smul_neg,← sub_eq_add_neg]
    exact (intrinsic_parts (θbar := θbar) x a).1
  have hb₀ : θbar x (baseBar a) = -X₀ + Complex.I • Y₀ := by
    rw [hy,smul_neg,← sub_eq_add_neg]
    exact (intrinsic_parts (θ := θ) x a).2
  change ‖e (θbar x (baseBar a))‖ ^ 2 - ‖e (θ.field x a)‖ ^ 2 =
    4 * m.value (mlieBracket IX (T a) (T b)) x
  rw [ht₀,hb₀,map_add,map_add,map_neg,map_smul,higgs_norm_identity,
    FiberComoment.value_eq _ _ hz,hμ]
  change 4 * (inner ℂ (E.toEuclidean (realVertical P x X₀))
    (E.toEuclidean (realVertical P x Y₀))).im = _
  rw [E.isometric,fiberHermitian_im]

variable (u : SmoothSection B V P.f)
    {ζ : Subfibrations.TwoForm B S}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (corr : BaseCorrection (P := P) H m Ω ζ)
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD' : InducesDbar P H D)
    {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B)

local notation "W" => (fun y => bilinear (Global.val Ω y))
local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))
local notation "C₀" => sectionComponents P u A D θ θbar fr e₀

include hD hs he ind corr hA hD' in
/-- The real form of Theorem 4.13 in arbitrary base frames. -/
theorem prime (s : S) :
    Frame.prime C₀ s - Frame.doublePrime C₀ s =
      contraction (fr s) (sectionForm u W s) +
        (∑ i, let a := fr s i
              m.value (curvatureAxis H s a (Complex.I • a)) (u.map s) +
              4 * m.value (thetaCommutator θ θbar s a) (u.map s)) -
      contraction (fr s) (fun v w => Global.val ζ s ![v,w]) := by
  have aux (i : Fin n) :
      (C₀ s i).prime - (C₀ s i).doublePrime =
        (verticalNormSq g (u.map s) (partialOp P u A s (fr s i)) -
          verticalNormSq g (u.map s) (dbar P u D s (baseBar (fr s i)))) +
        horizontalForm u H W s (fr s i) (Complex.I • fr s i) +
        (m.value (curvatureAxis H s (fr s i) (Complex.I • fr s i)) (u.map s) +
          4 * m.value (thetaCommutator θ θbar s (fr s i)) (u.map s)) -
        Global.val ζ s ![fr s i,Complex.I • fr s i] := by
    let b := fr s i
    let v := C₀ s i
    have hθ := (hD.theta_bracket_norm hs he H (u.map s) b).2
    have hζ := corr (u.map s) b (Complex.I • b)
    rw [u.right] at hθ hζ
    have hp : ‖v.p‖ ^ 2 = verticalNormSq g (u.map s) (partialOp P u A s b) :=
      fiberCoordinates_norm (verticalModel g (u.map s)) _
    have hq : ‖v.q‖ ^ 2 = verticalNormSq g (u.map s) (dbar P u D s (baseBar b)) :=
      fiberCoordinates_norm (verticalModel g (u.map s)) _
    change ‖v.b‖ ^ 2 - ‖v.t‖ ^ 2 = _ at hθ
    change horizontalForm u H W s b (Complex.I • b) + _ =
      Global.val ζ s ![b,Complex.I • b] at hζ
    change ‖v.p‖ ^ 2 + ‖v.b‖ ^ 2 - (‖v.q‖ ^ 2 + ‖v.t‖ ^ 2) = _
    linarith only [hp,hq,hθ,hζ]
  have h := nonlinearBKN g u H W A D hA hD' ind s (fr s)
  rw [contraction_sub] at h
  unfold Frame.prime Frame.doublePrime
  rw [← Finset.sum_sub_distrib]
  simp_rw [aux]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  change partialOpSq g u A (fr s) s - dbarOpSq g u D (fr s) s +
    contraction (fr s) (horizontalForm u H W s) + _ - _ = _
  rw [h,sub_add_cancel]
  rfl

end FiberDomain

namespace AdaptedCoordinates.RealFormData

variable [ConnectedSpace Y] (r : RealFormData P θ)
    (hm : r.InDomain m)
    (hl : RelativeLaw g m) (he : Equivariant g m)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (hd : CurvatureInDomain H m)

include hm hl he ind ho hc hd in
/-- First assertion of Theorem 4.13 with only assumptions (1), (2)
and (4). The horizontal lift need not be relatively holomorphic. -/
theorem real_prime :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ BaseCorrection (P := P) H m Ω ζ ∧
      ∀ (u : SmoothSection B V P.f) {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B) (s : S),
        let e := fun t => fiberEquiv (verticalModel g (u.map t))
        let c := sectionComponents P u (RealConnection.quotientPartial P H)
          (RealConnection.quotientDbar P H) θ r.conjugate fr e
        Frame.prime c s - Frame.doublePrime c s =
          contraction (fr s) (sectionForm u (fun y => bilinear (Global.val Ω y)) s) +
            (∑ i, let a := fr s i
                  m.value (curvatureAxis H s a (Complex.I • a)) (u.map s) +
                  4 * m.value (thetaCommutator θ r.conjugate s a) (u.map s)) -
          contraction (fr s) (fun v w => Global.val ζ s ![v,w]) := by
  obtain ⟨ζ,⟨hs,hζ⟩,_⟩ := BaseCorrection.existsUnique ind ho hc hl hd
  refine ⟨ζ,⟨hs,hζ,?_⟩,fun η hη => hη.2.1.unique hζ⟩
  intro u n fr s
  exact (r.domain hm).prime r.smooth he u ind hζ _ _
    (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H) fr s

end AdaptedCoordinates.RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian
