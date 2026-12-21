import NonlinearBKNMorphism.Geometry.Correspondence.ChartPseudoParts
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicOperators

/-!
# Lifting and the mixed curvature on the original bundle

The real lift and the two Higgs fields determine all the coefficients
in every adapted chart. The induced operators have the lifting property,
and the curvature of their sum splits in two independent directions.
No Hamiltonian, parallelism or vanishing condition is used.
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

local instance liftedCurvBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance liftedCurvBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance liftedCurvBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


open Linearization

namespace RelativePair

variable {x : X} {U : Opens (B × V)} {ι : Type l}
    (r : RelativePair H θ θbar) (c : AdaptedCoordinates (P := P) H x U ι)

/-- Lemma 4.9, lifting for both quotient splittings of the corrected lift. -/
theorem shifted_lifting [PreconnectedSpace Y] :
    let K := totalConnection P H θ θbar r.conjugate
    RelativeLift (RealConnection.quotientPartial P K) ∧ Lifting (RealConnection.quotientDbar P K) := by
  obtain ⟨U,ι,⟨e⟩⟩ := adapted_of_bundle P H
  exact (AdaptedCoordinates.shifted_lifts_iff e (θ := θ) (θbar := θbar)
    (K := totalConnection P H θ θbar r.conjugate) (fun _ _ => rfl)
    r.hpartial r.hdbar).mpr (fun y => (e y).relative_generators r.conjugate r.generators)

include r in
theorem unique_pair :
    ∃! q : CoordinatePair U ι, ∀ a,
      c.charts.Related (horizontalAxis H (P.f x) a) a (q.Γ a) ∧
      c.charts.Related (realGenerator θ θbar (P.f x) a) 0 (q.R a) := by
  obtain ⟨pH,pR⟩ := projects (H := H) (θ := θ) (θbar := θbar) (P.f x) c.charts c.region c.adapt
  obtain ⟨Γ,hΓ,_⟩ := c.charts.realize (lifts (P := P) H (P.f x))
    (fun _ y hy => horizontal_smooth (K := H) (c.region y hy) _)
    (c.relative_of_quotients r.hpartial r.hdbar) pH
  obtain ⟨R,hR,_⟩ := c.charts.realize (GeometricData.generators θ θbar (P.f x))
    (fun _ y hy => realGenerator_smooth H r.conjugate _ _ y (c.region y hy))
    (c.relative_generators r.conjugate r.generators) pR
  have h (a : B) : c.charts.Related (horizontalAxis H (P.f x) a) a (Γ a) ∧
      c.charts.Related (realGenerator θ θbar (P.f x) a) 0 (R a) := by
    have e : axisCoord (P.f x) a = a :=
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := P.f x)) a
    have p : c.charts.Related (horizontalAxis H (P.f x) (axisCoord (P.f x) a)) a (Γ a) := hΓ a
    have q : c.charts.Related (realGenerator θ θbar (P.f x) (axisCoord (P.f x) a)) 0 (R a) := hR a
    rw [e] at p q
    exact ⟨p,q⟩
  refine ⟨⟨Γ,R⟩,h,?_⟩
  rintro ⟨Γ',R'⟩ h'
  have e₁ : Γ' = Γ := LinearMap.ext fun a => ((h' a).1.unique (h a).1)
  have e₂ : R' = R := LinearMap.ext fun a => ((h' a).2.unique (h a).2)
  rw [e₁,e₂]

def coefficientPair : CoordinatePair U ι := (r.unique_pair c).choose

theorem related_lift (a : B) :
    c.charts.Related (horizontalAxis H (P.f x) a) a ((r.coefficientPair c).Γ a) :=
  ((r.unique_pair c).choose_spec.1 a).1

theorem related_gen (a : B) :
    c.charts.Related (realGenerator θ θbar (P.f x) a) 0 ((r.coefficientPair c).R a) :=
  ((r.unique_pair c).choose_spec.1 a).2

theorem read_pair (i : ι) {t : B × V} (ht : t ∈ U) (a : B) :
    ((r.coefficientPair c).Γ a i).val t = c.horizontalPart i t a ∧
    ((r.coefficientPair c).R a i).val t = c.generatorPart θ θbar i t a := by
  have e : axisCoord (P.f x) a = a :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := P.f x)) a
  have p := r.related_lift c a
  have q := r.related_gen c a
  have ha : c.charts.Related (horizontalAxis H (P.f x) (axisCoord (P.f x) a)) a
      ((r.coefficientPair c).Γ a) := by rwa [e]
  have hb : c.charts.Related (realGenerator θ θbar (P.f x) (axisCoord (P.f x) a)) 0
      ((r.coefficientPair c).R a) := by rwa [e]
  exact ⟨congrArg Prod.snd (ha.read i ht).symm,congrArg Prod.snd (hb.read i ht).symm⟩

theorem read_lie (a b : B) (Z : P.T10 x)
    (h : mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H (P.f x) a)
      (realGenerator θ θbar (P.f x) b) x = (realVertical P x Z).val) :
    ((r.coefficientPair c).realBracket a b c.index).val c.point = c.frame Z := by
  have p := ((r.related_lift c a).lie (r.related_gen c b)).read c.index c.mem
  rw [c.at_center,h,c.vertical] at p
  exact congrArg Prod.snd p.symm

theorem read_Higgs (a : B) :
    (r.coefficientPair c).thetaCoeff c.index a c.point = c.frame (θ.field x a) ∧
    (r.coefficientPair c).barCoeff c.index a c.point = c.frame (θbar x (baseBar a)) := by
  have e (v : B) : ((r.coefficientPair c).R v c.index).val c.point =
      c.frame (intrinsic θ θbar x v) := by
    have h := (r.related_gen c v).read c.index c.mem
    have eq := center_axis (P.f x) v
    rw [show axisCoord (P.f x) v = v from
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := P.f x)) v] at eq
    rw [c.at_center,realGenerator,eq,c.vertical] at h
    exact congrArg Prod.snd h.symm
  let Z (v : B) := ((r.coefficientPair c).R v c.index).val c.point
  change Z a - Complex.I • Z (Complex.I • a) = _ ∧ -(Z a + Complex.I • Z (Complex.I • a)) = _
  unfold Z
  rw [e,e,(intrinsic_parts (θ := θ) (θbar := θbar) x a).1,
    (intrinsic_parts (θ := θ) (θbar := θbar) x a).2,map_sub,map_smul,map_sub,map_neg,map_smul]
  exact ⟨rfl,by abel⟩

/-- In the same product chart, split the differential of a real lift
into its two complex types. -/
def liftCoeff (K : RealConnection B V P.f) (i : ι) (p : Bool) (a : B) (t : B × V) : V :=
  let Z := c.fiberComponent (lifts (P := P) K (P.f x)) i t
  if p then plusPart Z a else minusPart Z a

theorem original_pair (i : ι) {t : B × V} (ht : t ∈ U) (a : B) :
    (r.coefficientPair c).gamma i a t = liftCoeff c H i true a t ∧
    (r.coefficientPair c).deltaBar i a t = liftCoeff c H i false a t := by
  let Z (v : B) := ((r.coefficientPair c).Γ v i).val t
  change (2 : ℝ)⁻¹ • (Z a - Complex.I • Z (Complex.I • a)) = _ ∧
    (2 : ℝ)⁻¹ • (Z a + Complex.I • Z (Complex.I • a)) = _
  unfold Z
  rw [(r.read_pair c i ht a).1,(r.read_pair c i ht (Complex.I • a)).1]
  exact ⟨rfl,rfl⟩

theorem corrected_pair (i : ι) {t : B × V} (ht : t ∈ U) (a : B) (p : Bool) :
    ((r.coefficientPair c).coefficients i).total p t a =
      liftCoeff c (totalConnection P H θ θbar r.conjugate) i p a t := by
  let K := totalConnection P H θ θbar r.conjugate
  let Z (v : B) := ((r.coefficientPair c).Γ v i).val t
  let W (v : B) := ((r.coefficientPair c).R v i).val t
  let L := c.fiberComponent (lifts (P := P) K (P.f x)) i t
  let h := (2 : ℝ)⁻¹
  have e (v : B) : L v = Z v - Complex.I • (2 : ℂ) • W (Complex.I • v) := by
    unfold L W Z
    rw [c.relative_shift_formula (K := K) (θ := θ) (θbar := θbar) (fun _ _ => rfl) i t ht,
      (r.read_pair c i ht v).1,(r.read_pair c i ht (Complex.I • v)).2,
      map_neg,smul_neg,smul_neg,sub_eq_add_neg]
  have e' : L (Complex.I • a) = Z (Complex.I • a) + Complex.I • (2 : ℂ) • W a := by
    rw [e,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
    unfold W
    rw [map_neg]
    simp
  cases p
  · change h • (Z a + Complex.I • Z (Complex.I • a)) +
      -(W a + Complex.I • W (Complex.I • a)) = h • (L a + Complex.I • L (Complex.I • a))
    rw [e a,e',smul_add Complex.I,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
    unfold h
    rw [← Complex.coe_smul,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    module
  · change h • (Z a - Complex.I • Z (Complex.I • a)) +
      (W a - Complex.I • W (Complex.I • a)) = h • (L a - Complex.I • L (Complex.I • a))
    rw [e a,e',smul_add Complex.I,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
    unfold h
    rw [← Complex.coe_smul,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    module

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] in
private theorem curvature_congr {A D A' D' : B × V → V} {t : B × V} (a b : B)
    (hA : A =ᶠ[𝓝 t] A') (hD : D =ᶠ[𝓝 t] D') :
    chartCurvature true false A D t a b = chartCurvature true false A' D' t a b := by
  have h₁ : ContinuousAt (fun s => (s,t.2)) t.1 := continuousAt_id.prodMk_nhds continuousAt_const
  have h₂ : ContinuousAt (fun z => (t.1,z)) t.2 := continuousAt_const.prodMk_nhds continuousAt_id
  have e {u v : B × V → V} (h : u =ᶠ[𝓝 t] v) :
      fderiv ℝ (fun b => u (b,t.2)) t.1 = fderiv ℝ (fun b => v (b,t.2)) t.1 ∧
      fderiv ℂ (fun z => u (t.1,z)) t.2 = fderiv ℂ (fun z => v (t.1,z)) t.2 :=
    ⟨(h.comp_tendsto h₁).fderiv_eq,(h.comp_tendsto h₂).fderiv_eq⟩
  simp only [chartCurvature,fieldBracket,delta,Prod.mk.eta,
    (e hA).1,(e hA).2,(e hD).1,(e hD).2,hA.eq_of_nhds,hD.eq_of_nhds]

/-- Lemma 4.9 in arbitrary directions. Both curvature terms are computed
from the lifts themselves. The two Higgs coefficients are identified
in the complex vertical tangent by `read_Higgs`. -/
theorem lifted_curvature (i : ι) (t : B × V) (ht : t ∈ U) (a b : B) :
    let q := r.coefficientPair c
    let K := totalConnection P H θ θbar r.conjugate
    chartCurvature true false (liftCoeff c K i true a) (liftCoeff c K i false b) t a b =
      chartCurvature true false (liftCoeff c H i true a) (liftCoeff c H i false b) t a b +
      q.Gprime i t a b + q.Gdouble i t a b +
      fieldBracket (fun z => q.thetaCoeff i a (t.1,z)) (fun z => q.barCoeff i b (t.1,z)) t.2 := by
  let q := r.coefficientPair c
  let K := totalConnection P H θ θbar r.conjugate
  have h (p : Bool) (v : B) :
      (fun z => (q.coefficients i).total p z v) =ᶠ[𝓝 t] liftCoeff c K i p v :=
    (U.isOpen.eventually_mem ht).mono fun _ hz => r.corrected_pair c i hz v p
  have ha : q.gamma i a =ᶠ[𝓝 t] liftCoeff c H i true a :=
    (U.isOpen.eventually_mem ht).mono fun _ hz => (r.original_pair c i hz a).1
  have hb : q.deltaBar i b =ᶠ[𝓝 t] liftCoeff c H i false b :=
    (U.isOpen.eventually_mem ht).mono fun _ hz => (r.original_pair c i hz b).2
  have hv := q.mixed_curvature i t ht a b
  rw [curvature_congr a b (h true a) (h false b),curvature_congr a b ha hb] at hv
  exact hv

end RelativePair
end NonlinearBKNMorphism.Graphs.Hamiltonian
