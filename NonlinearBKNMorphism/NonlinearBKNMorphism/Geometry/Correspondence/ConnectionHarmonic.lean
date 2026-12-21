import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionFields
import NonlinearBKNMorphism.Geometry.Correspondence.FiberAdapted
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism

/-!
# Harmonicity in flat frames

In a chart of the flat connection the horizontal component of the
reduced connection determines the generator, including the factor
of two and the reversal of type in the conjugate term.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

open GeometricData Filter

set_option maxHeartbeats 800000
variable {K : RealConnection B V P.f}

/-- The rotation of the displacement gives twice the real field. -/
theorem displacement_field
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a) (y : X) (b : B) :
    (2 : ℝ) • realField θ θbar b y =
      (inducedJ P H).J y (H.lift y (Complex.I • b) - K.lift y (Complex.I • b)) := by
  have he : realShift P θ θbar y (Complex.I • b) =
      (inducedJ P H).J y ((2 : ℝ) • realField θ θbar b y) := by
    rw [realShift_I,two_smul,map_add]
    have hi : θ.field y b + -θbar y (baseBar b) =
        intrinsic θ θbar y b + intrinsic θ θbar y b := by
      unfold intrinsic
      module
    simp only [realField,(inducedJ P H).vertical,← realVertical_I]
    change _ = vr (Complex.I • (intrinsic θ θbar y b).val) +
      vr (Complex.I • (intrinsic θ θbar y b).val)
    rw [← vr_add,← smul_add,← Submodule.coe_add,← hi,Submodule.coe_add,Submodule.coe_neg]
    simp only [vr_smul,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_sub,vi_add,vi_neg]
    abel
  rw [← hs,add_comm (H.lift y _),sub_add_cancel_right,he,map_neg,
    (inducedJ P H).square,neg_neg]

namespace AdaptedCoordinates

variable (c : AdaptedCoordinates (P := P) H x U ι)

/-- The second component of every horizontal lift for K vanishes. -/
def FlatChart (K : RealConnection B V P.f) : Prop :=
  ∀ i t, t ∈ U → ∀ a, (c.charts.push (lifts (P := P) K (P.f x)) a i t).2 = 0

omit [SecondCountableTopology S] [T2Space S] in
theorem axis_I (s r : S) (hr : r ∈ (chartAt B s).source) (b : B) :
    baseAxis s (axisCoord s (Complex.I • b)) r =
      Complex.I • baseAxis s (axisCoord s b) r := by
  let _ := realBaseSmooth B S
  have h₁ := (chartAt B s).open_source.mem_nhds (mem_chart_source B s)
  have h₂ := (chartAt B s).open_target.mem_nhds ((chartAt B s).map_source hr)
  have h := (Suspension.complex_iff s
    ((contMDiffOn_chart (I := 𝓘(ℝ,B)) (x := s) (n := ∞)).contMDiffAt h₁
      |>.mdifferentiableAt (by simp))).mp
    ((contMDiffOn_chart (I := 𝓘(ℂ,B)) (x := s) (n := 1)).contMDiffAt h₁
      |>.mdifferentiableAt (by simp)) b
  have h' := (Suspension.complex_iff (chartAt B s r)
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (x := s) (n := ∞)).contMDiffAt h₂
      |>.mdifferentiableAt (by simp))).mp
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ,B)) (x := s) (n := 1)).contMDiffAt h₂
      |>.mdifferentiableAt (by simp)) (axisCoord s b)
  have e : axisCoord s (Complex.I • b) = Complex.I • axisCoord s b := h
  rw [e]
  exact h'

theorem flat_displacement (hK : c.FlatChart K)
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : B × F) (ht : t ∈ U) (a : B) :
    (2 : ℝ) • c.generatorPart θ θbar i t a =
      Complex.I • c.horizontalPart i t (Complex.I • a) := by
  let y := c.charts.p i t
  let s := P.f x
  let b := baseAxis s (axisCoord s a) (P.f y)
  let C := D (B × V) (B × F) (c.charts.p i).symm y
  have proj (L : RealConnection B V P.f) :
      C (L.lift y (Complex.I • b)) =
        (Complex.I • a,(c.charts.push (lifts (P := P) L s) (Complex.I • a) i t).2) := by
    have h := (projects (P := P) (H := L) (θ := θ) (θbar := θbar)
      s c.charts c.region c.adapt).1 (Complex.I • a) i t ht
    have he : (lifts (P := P) L s) (Complex.I • a) y = L.lift y (Complex.I • b) := by
      unfold b
      change L.lift y (baseAxis s (axisCoord s (Complex.I • a)) (P.f y)) = _
      rw [axis_I s _ (c.region _ (c.charts.covers i ht))]
    rw [← he]
    exact Prod.ext h rfl
  have diff : C (H.lift y (Complex.I • b) - K.lift y (Complex.I • b)) =
      (0,c.horizontalPart i t (Complex.I • a)) := by
    have e : C (H.lift y (Complex.I • b) - K.lift y (Complex.I • b)) =
        C (H.lift y (Complex.I • b)) - C (K.lift y (Complex.I • b)) :=
      map_sub C (H.lift y (Complex.I • b)) (K.lift y (Complex.I • b))
    rw [e,proj,proj]
    unfold s
    rw [hK i t ht]
    exact Prod.ext (sub_self _) (sub_zero _)
  have hol := c.hol i t ht (c.horizontalPart i t (Complex.I • a))
  rw [← diff] at hol
  unfold C y at hol
  have dp := c.charts.dp_dq ht i (H.lift y (Complex.I • b) - K.lift y (Complex.I • b))
  erw [dp,← displacement_field hs] at hol
  have rot := congrArg C hol
  unfold C y at rot
  rw [c.charts.dq_dp ht i] at rot
  have e : C ((2 : ℝ) • realField θ θbar b y) = (2 : ℝ) • C (realField θ θbar b y) :=
    map_smul C (2 : ℝ) (realField θ θbar b y)
  erw [e] at rot
  exact congrArg Prod.snd rot.symm

theorem flat_generator (hK : c.FlatChart K)
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : B × F) (ht : t ∈ U) (a : B) :
    c.generatorPart θ θbar i t a =
      (2 : ℝ)⁻¹ • Complex.I • c.horizontalPart i t (Complex.I • a) := by
  rw [← c.flat_displacement hK hs i t ht a,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem flat_relative (hK : c.FlatChart K)
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (hH : c.charts.RelativeHol (lifts (P := P) H (P.f x))) :
    c.charts.RelativeHol (generators θ θbar (P.f x)) := by
  intro a i t ht
  have h := hH (Complex.I • a) i t ht
  have h' := (h.const_smul Complex.I).const_smul ((2 : ℂ)⁻¹)
  apply h'.congr_of_eventuallyEq
  have hm : ContinuousAt (fun z => (t.1,z)) t.2 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hm (U.isOpen.mem_nhds ht)] with z hz
  have e := c.flat_generator hK hs i (t.1,z) hz a
  rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat] at e
  exact e

theorem flat_parts (hK : c.FlatChart K)
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : B × F) (ht : t ∈ U) (a : B) :
    linearPart (c.generatorPart θ θbar i t) a = -plusPart (c.horizontalPart i t) a ∧
    antiPart (c.generatorPart θ θbar i t) a = minusPart (c.horizontalPart i t) a := by
  let A := c.horizontalPart i t
  let R := c.generatorPart θ θbar i t
  change R a - Complex.I • R (Complex.I • a) =
    -((2 : ℝ)⁻¹ • (A a - Complex.I • A (Complex.I • a))) ∧
    R a + Complex.I • R (Complex.I • a) =
    (2 : ℝ)⁻¹ • (A a + Complex.I • A (Complex.I • a))
  unfold R A
  rw [c.flat_generator hK hs i t ht,c.flat_generator hK hs i t ht,smul_smul,
    Complex.I_mul_I,neg_one_smul,map_neg,smul_comm Complex.I ((2 : ℝ)⁻¹)]
  simp only [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg,smul_add,smul_sub]
  constructor <;> abel

open Linearization NzLean.DifferentialGeometry.Lemma232
open private HolomorphicAxes.curvature_germ from
  NonlinearBKNMorphism.Geometry.Correspondence.NaturalTensors

theorem flat_values (hK : c.FlatChart K)
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : B × F) (ht : t ∈ U) (a : B) :
    (∀ p, (c.coefficients θ θbar i).total p t a = 0) ∧
    (c.coefficients θ θbar i).theta t a = -plusPart (c.horizontalPart i t) a := by
  obtain ⟨h,h'⟩ := c.flat_parts hK hs i t ht a
  refine ⟨?_,h⟩
  rintro (_|_)
  · change minusPart (c.horizontalPart i t) a + -antiPart (c.generatorPart θ θbar i t) a = _
    rw [h',add_neg_cancel]
  · change plusPart (c.horizontalPart i t) a + linearPart (c.generatorPart θ θbar i t) a = _
    rw [h,add_neg_cancel]

omit [FiniteDimensional ℂ B] in
private theorem zero_curvature (p q : Bool) (t : B × F) (a b : B) :
    chartCurvature p q (fun _ => 0) (fun _ => 0) t a b = 0 := by
  cases p <;> cases q <;> simp [chartCurvature,delta,fieldBracket,splitC,
    NzLean.ComplexGeometry.AssociatedBundle.coeff10,NzLean.ComplexGeometry.AssociatedBundle.coeff01]

def antiLift (i : ι) (a : B) (t : B × F) := minusPart (c.horizontalPart i t) a
def negLift (i : ι) (a : B) (t : B × F) := -plusPart (c.horizontalPart i t) a

/-- The residual equations involve only the reduced connection in
flat product coordinates. -/
def FlatEquations : Prop :=
  ∀ i t, t ∈ U → ∀ a b,
    chartCurvature false false (c.antiLift i a) (c.antiLift i b) t a b = 0 ∧
    mixedPseudo (c.antiLift i b) (c.negLift i a) t b = 0 ∧
    fieldBracket (fun z => c.negLift i a (t.1,z)) (fun z => c.negLift i b (t.1,z)) t.2 = 0

theorem flat_tensors (hK : c.FlatChart K)
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : B × F) (ht : t ∈ U) (a b : B) :
    (c.coefficients θ θbar i).tensors t.1 t.2 a b =
      (0,chartCurvature false false (c.antiLift i a) (c.antiLift i b) t a b,
        mixedPseudo (c.antiLift i b) (c.negLift i a) t b,
        fieldBracket (fun z => c.negLift i a (t.1,z)) (fun z => c.negLift i b (t.1,z)) t.2) := by
  let C := c.coefficients θ θbar i
  have hT (p : Bool) (v : B) : (fun z => C.total p z v) =ᶠ[𝓝 t] fun _ => 0 :=
    (U.isOpen.eventually_mem ht).mono fun _ h => (c.flat_values hK hs i _ h v).1 p
  have hD (v : B) : (fun z => C.dbar z v) =ᶠ[𝓝 t] c.antiLift i v := .rfl
  have hφ (v : B) : (fun z => C.theta z v) =ᶠ[𝓝 t] c.negLift i v :=
    (U.isOpen.eventually_mem ht).mono fun _ h => (c.flat_values hK hs i _ h v).2
  exact Prod.ext (funext fun p => funext fun q =>
    (HolomorphicAxes.curvature_germ a b p q (hT p a) (hT q b)).1.trans (zero_curvature p q t a b))
    (Prod.ext rfl
      (Prod.ext (HolomorphicAxes.curvature_germ a b true false (hφ a) (hD b)).2.1
        (HolomorphicAxes.curvature_germ a b true true (hφ a) (hφ b)).2.2))

theorem harmonic_iff_flat (hK : c.FlatChart K)
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a) :
    c.Harmonic θ θbar ↔ c.FlatEquations := by
  have h (i : ι) (t : B × F) (ht : t ∈ U) (a b : B) :
      (c.coefficients θ θbar i).tensors t.1 t.2 a b = 0 ↔
        chartCurvature false false (c.antiLift i a) (c.antiLift i b) t a b = 0 ∧
        mixedPseudo (c.antiLift i b) (c.negLift i a) t b = 0 ∧
        fieldBracket (fun z => c.negLift i a (t.1,z)) (fun z => c.negLift i b (t.1,z)) t.2 = 0 := by
    rw [c.flat_tensors hK hs i t ht]
    simp [Prod.ext_iff]
  exact ⟨fun h₀ i t ht a b => (h i t ht a b).mp (h₀ i t ht a b),
    fun h₀ i t ht a b => (h i t ht a b).mpr (h₀ i t ht a b)⟩

end AdaptedCoordinates

open ConnectionFields

/-- Membership of the rotation of the connection difference in the
Hamiltonian Lie algebra, before the type decomposition. -/
def RotatedDomain (P : ComplexFiberBundleOver B V X S Y)
    (H K : RealConnection B V P.f) (m : FiberComoment B V P.f) : Prop :=
  ∀ s a, FiberComoment.along P.f
    (fun y => (inducedJ P H).J y (H.lift y a - K.lift y a)) s ∈ m.space s

theorem RotatedDomain.generators {m : FiberComoment B V P.f} (h : RotatedDomain P H K m) :
    FiberDomain (theta P H K) (thetaBar P H K) m := by
  intro s b
  have e : FiberComoment.along P.f (realField (theta P H K) (thetaBar P H K) b) s =
      (2 : ℝ)⁻¹ • FiberComoment.along P.f
        (fun y => (inducedJ P H).J y (H.lift y (Complex.I • b) - K.lift y (Complex.I • b))) s := by
    funext y
    change realField _ _ b y.val =
      (2 : ℝ)⁻¹ • (inducedJ P H).J y.val
        (H.lift y.val (Complex.I • b) - K.lift y.val (Complex.I • b))
    rw [← displacement_field (recover P H K),inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [e]
  exact (m.space s).smul_mem _ (h s _)

namespace AdaptedCoordinates

variable (c : AdaptedCoordinates (P := P) H x U ι)

/-- The lifted fields and all regularity and admissibility tests
of the local operator model arise from the pair of connections. -/
def axesOfConnections {m : FiberComoment B V P.f} (hK : c.FlatChart K)
    (hH : c.charts.RelativeHol (lifts (P := P) H (P.f x))) (hm : RotatedDomain P H K m) :
    HolomorphicAxes H (theta P H K) (thetaBar P H K) m x U ι where
  coordinates := c
  horizontal := hH
  vertical := c.flat_relative hK (recover P H K) hH
  adapted := hm.generators.admissible H (smooth_bar P H K) _

end AdaptedCoordinates
end NonlinearBKNMorphism.Graphs.Hamiltonian
