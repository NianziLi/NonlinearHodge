import NonlinearBKNMorphism.Geometry.Linearization.FiberConnection
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RelativeTangent

/-!
# Centered coordinates and the pullback Chern connection

The chart for Theorem 4.28 is obtained from the two actual quotient
splittings and the two vertical fields. The two equations on the
section imply the simultaneous vanishing used for linearization.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local instance realBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
/-- A chart of the first paper covering the zero graph over its base.
The real regularity of the base chart is used to differentiate smooth fields. -/
structure Centered (P : ComplexFiberBundleOver B E X S Y) (u : SmoothSection B E P.f)
    extends Adapted (B := B) (V := E) P.f P.J where
  real : ContMDiffOn IB IB ∞ base base.source
  invReal : ContMDiffOn IB IB ∞ base.symm base.target
  source : ∀ s ∈ base.source, u.map s ∈ total.source
  zero : ∀ s ∈ base.source, (total (u.map s)).2 = 0

namespace Centered

variable (C : Centered P u) {s : S} {y : B × E}

def product : ProductChart P E where
  d := C.base
  c := C.total
  base := C.base_holomorphic.of_le (by simp)
  invBase := C.base_inverse.of_le (by simp)
  real := C.real
  invReal := C.invReal
  chart := C.total_smooth
  inv := C.total_inverse
  «over» x hx := ⟨C.lies_over x hx,C.projection x hx⟩
  cr := C.fiber_holomorphic

theorem section_coord (hs : s ∈ C.base.source) : C.total (u.map s) = (C.base s,0) := by
  apply Prod.ext
  · rw [C.projection _ (C.source s hs),u.right]
  · exact C.zero s hs

theorem point (hs : s ∈ C.base.source) : C.product.point u s = (C.base s,0) :=
  (C.product.point_eq (u := u) (s := s) (C.source s hs)).trans (C.section_coord hs)

theorem target (hs : s ∈ C.base.source) : (C.base s,(0:E)) ∈ C.total.target := by
  rw [← C.section_coord hs]
  exact C.total.map_source (C.source s hs)

theorem inverse (hs : s ∈ C.base.source) : C.total.symm (C.base s,0) = u.map s := by
  rw [← C.section_coord hs, C.total.left_inv (C.source s hs)]

theorem graph_zero (hs : s ∈ C.base.source) :
    C.product.localGraph u =ᶠ[𝓝 (C.base s)] fun _ => 0 := by
  filter_upwards [C.base.open_target.mem_nhds (C.base.map_source hs)] with t ht
  exact C.zero _ (C.base.map_target ht)

theorem in_base (hy : y ∈ C.total.target) : y.1 ∈ C.base.target := by
  have h := C.projection _ (C.total.map_target hy)
  rw [C.total.right_inv hy] at h
  rw [h]
  exact C.base.map_source (C.lies_over _ (C.total.map_target hy))

/-- Coordinates of the two nonlinear fields and the metric. -/
structure Operators (P : ComplexFiberBundleOver B E X S Y) where
  A : AlmostConnection P
  D : QuotientDbar P
  θ : AlmostHiggsField P
  θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x
  g : (x : X) → P.T10 x → P.T10 x → ℝ

variable (O : Operators P)

abbrev horizontal (p : Bool) (b : B) := C.product.field O.A O.D p b

theorem horizontal_linear (hy : y ∈ C.total.target) (p : Bool) (a b : B) (r : ℂ) :
    C.horizontal O p (a+b) y = C.horizontal O p a y + C.horizontal O p b y ∧
    C.horizontal O p (r • b) y = twist p r • C.horizontal O p b y :=
  coefficient_linear O.A O.D (y := y) (k := C.total.symm) (g := C.product.g)
    (e := C.base.symm) (C.product.cr _ (C.total.map_target hy))
      (C.product.inv_complex (C.in_base hy)) p a b r

/-- The sum of the two horizontal coefficients is real-linear in the
base direction. Extend by zero outside the coordinate domain. -/
def realLift : B →ₗ[ℝ] FieldCoeff B E := by
  classical
  refine { toFun := fun b y => if y ∈ C.total.target then
      C.horizontal O true b y + C.horizontal O false b y else 0
           map_add' := ?_
           map_smul' := ?_ }
  · intro a b
    funext y
    by_cases h : y ∈ C.total.target
    · simp only [ite_eq_left h,Pi.add_apply,(C.horizontal_linear O h true a b 1).1,
        (C.horizontal_linear O h false a b 1).1]
      abel
    · simp [h]
  · intro r b
    funext y
    by_cases h : y ∈ C.total.target
    · have hr : r • b = (r : ℂ) • b := Complex.coe_smul r b |>.symm
      simp only [ite_eq_left h,Pi.smul_apply,hr,(C.horizontal_linear O h true b b r).2,
        (C.horizontal_linear O h false b b r).2]
      simp [twist,smul_add]
    · simp [h]

theorem realLift_eq (hy : y ∈ C.total.target) (b : B) :
    C.realLift O b y = C.horizontal O true b y + C.horizontal O false b y := by
  classical
  simp [realLift,hy]

/-- Base direction of a constant coordinate field. -/
def direction (t : B) : B →ₗ[ℂ] B := (mfderiv IC IC C.base.symm t).toLinearMap

theorem direction_eq (hy : y ∈ C.total.target) (b : B) :
    C.direction y.1 b = Linearization.baseD C.base.symm y.1 b := by
  have ht := C.in_base hy
  have h : C.base ∘ C.base.symm =ᶠ[𝓝 y.1] id := by
    filter_upwards [C.base.open_target.mem_nhds ht] with t h'
    exact C.base.right_inv h'
  have e := h.mfderiv_eq (I := IC) (I' := IC)
  have hi : MDifferentiableAt IC IC C.base.symm y.1 := (C.product.inv_hol ht).mdifferentiableAt two_ne_zero
  have hd : MDifferentiableAt IC IC C.base (C.base.symm y.1) := (C.product.base_hol (C.base.map_target ht)).mdifferentiableAt two_ne_zero
  rw [mfderiv_comp _ hd hi, mfderiv_id] at e
  apply (C.base_regular _ (C.base.map_target ht)).injective
  exact (DFunLike.congr_fun e b).trans (C.product.base_right ht b).symm

def theta : B →ₗ[ℂ] FieldCoeff B E := by
  classical
  refine { toFun := fun b y => if h : y ∈ C.total.target then
      C.product.frame (C.total.map_target h) (O.θ.field (C.total.symm y) (C.direction y.1 b))
      else 0
           map_add' := ?_
           map_smul' := ?_ }
  · intro a b
    funext y
    by_cases h : y ∈ C.total.target <;> simp [h]
  · intro r b
    funext y
    by_cases h : y ∈ C.total.target <;> simp [h]

def thetaBar : B →ₗ⋆[ℂ] FieldCoeff B E := by
  classical
  refine { toFun := fun b y => if h : y ∈ C.total.target then
      C.product.frame (C.total.map_target h) (O.θbar (C.total.symm y) (baseBar (C.direction y.1 b))) else 0
           map_add' := ?_
           map_smul' := ?_ }
  · intro a b
    funext y
    by_cases h : y ∈ C.total.target <;> simp [h]
  · intro r b
    funext y
    by_cases h : y ∈ C.total.target <;> simp [h]

/-- All four entries are calculated in the actual vertical frame. -/
def data : Chart B E := by
  classical
  exact { H := C.realLift O
          T := C.theta O
          U := C.thetaBar O
          g := fun t z a b => if h : (t,z) ∈ C.total.target then
            O.g (C.total.symm (t,z))
              ((C.product.frame (C.total.map_target h)).symm a)
              ((C.product.frame (C.total.map_target h)).symm b)
            else 0 }

theorem theta_eq (hy : y ∈ C.total.target) (b : B) :
    (C.data O).T b y = readCoord (fiberComponentD B E C.product.g (C.total.symm y))
      (O.θ.field (C.total.symm y) (C.direction y.1 b)).val := by
  classical
  change C.theta O b y = _
  simp only [theta,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hy]
  rfl

theorem thetaBar_eq (hy : y ∈ C.total.target) (b : B) :
    (C.data O).U b y = readCoord (fiberComponentD B E C.product.g (C.total.symm y))
      (O.θbar (C.total.symm y) (baseBar (C.direction y.1 b))).val := by
  classical
  change C.thetaBar O b y = _
  simp only [thetaBar,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hy]
  rfl

variable (hs : s ∈ C.base.source)

include hs in
theorem hreg (hA : RelativeLift O.A) (hD : Lifting O.D) (p : Bool) (v : B) :
    Regular (C.horizontal O p v) (C.base s) := by
  have h : PreservesAnti P (liftClass P O.A O.D p) := by
    cases p
    · exact hD
    · exact hA
  constructor
  · have d := C.product.field_smooth O.A O.D (u := u) (s := s) (C.source _ hs) p v
    rw [C.point hs] at d
    exact d.of_le (by simp)
  filter_upwards [C.base.open_target.mem_nhds (C.base.map_source hs)] with t ht
  have q := C.product.field_relative (u := u) (s := C.base.symm t)
    (C.source _ (C.base.map_target ht)) p h v
  rw [C.point (C.base.map_target ht), C.base.right_inv ht] at q
  exact q.fiber

include hs in
theorem lift_germ (v : B) :
    (C.data O).H v =ᶠ[𝓝 (C.base s,0)] C.horizontal O true v + C.horizontal O false v := by
  filter_upwards [C.total.open_target.mem_nhds (C.target hs)] with y hy
  exact C.realLift_eq O hy v

include hs in
theorem regular_realLift (hA : RelativeLift O.A) (hD : Lifting O.D) (v : B) :
    Regular ((C.data O).H v) (C.base s) := by
  have hr := (C.hreg O hs hA hD true v).add (C.hreg O hs hA hD false v)
  refine ⟨hr.smooth.congr_of_eventuallyEq (C.lift_germ O hs v),?_⟩
  have d : ContinuousAt (fun t => (t,(0:E))) (C.base s) := continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hr.hol, d.eventually (C.total.open_target.mem_nhds (C.target hs))] with t h ht
  apply h.congr_of_eventuallyEq
  have k : ContinuousAt (fun z : E => (t,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [k.eventually (C.total.open_target.mem_nhds ht)] with z hz
  exact C.realLift_eq O hz v

include hs in
/-- In coordinates centered on the section the first derivative vanishes
precisely when the corresponding projected lift vanishes there. -/
theorem lift_zero (hp : partialOp P u O.A s = 0) (hd : Sections.dbar P u O.D s = 0)
    (p : Bool) (v : B) : C.horizontal O p v (C.base s,0) = 0 := by
  have h := intrinsic_eq_defect P u O.A O.D
    (C.product.adapted (u := u) (s := s) (C.source s hs)) p v
  have e : intrinsic P u O.A O.D p C.base.symm C.product.g v (C.base s) = 0 := by
    unfold intrinsic
    rw [C.base.left_inv hs]
    cases p <;> simp [hp,hd,readCoord]
  change intrinsic P u O.A O.D p C.base.symm C.product.g v (C.base s) =
    defect p (C.horizontal O p v) (C.product.localGraph u) v (C.base s) at h
  have hg : C.product.localGraph u (C.base s) = 0 := (C.graph_zero hs).eq_of_nhds
  rw [e, defect, hg, delta_congr (C.graph_zero hs)] at h
  have dz : delta p (fun _ : B => (0:E)) (C.base s) v = 0 := by
    cases p <;> simp [delta,splitC,NzLean.ComplexGeometry.AssociatedBundle.coeff10,
      NzLean.ComplexGeometry.AssociatedBundle.coeff01]
  rw [dz, zero_sub,eq_neg_iff_add_eq_zero,zero_add] at h
  exact h

variable {K : RealConnection B E P.f}
    (hK : IsTotalConnection P O.A O.D O.θ O.θbar K)
    (hu : IsHiggsSection P u O.D O.θ) (hf : IsFlat u K)

include hs hK hu hf in
theorem zeros :
    (∀ p v, C.horizontal O p v (C.base s,0) = 0) ∧
      (∀ v, (C.data O).T v (C.base s,0) = 0) ∧
      (∀ v, (C.data O).U v (C.base s,0) = 0) := by
  obtain ⟨hd,ht⟩ := (isHiggsSection_iff P u O.D O.θ).mp hu
  obtain ⟨hp,hb⟩ := (flat_iff_components P u O.A O.D O.θ O.θbar hK).mp hf
  have ht₀ : O.θ.field (u.map s) = 0 := ht s
  have hb₀ : O.θbar (u.map s) = 0 := (hb s).symm.trans (hd s)
  refine ⟨C.lift_zero O hs ((hp s).trans (ht s)) (hd s), ?_, ?_⟩
  · intro v
    rw [C.theta_eq O (C.target hs),C.inverse hs,ht₀]
    simp [readCoord]
  · intro v
    rw [C.thetaBar_eq O (C.target hs),C.inverse hs,hb₀]
    simp [readCoord]

include hs hK hu hf in
theorem higgsFlat : (C.data O).HiggsFlatAt (C.base s) := by
  obtain ⟨hh,ht,hb⟩ := C.zeros O hs hK hu hf
  have hz (v : B) : (C.data O).H v (C.base s,0) = 0 := by
    rw [(C.lift_germ O hs v).eq_of_nhds]
    simp [hh]
  refine ⟨?_,ht,?_⟩
  · intro v
    simp [part01,hz]
  · intro v
    simp [Chart.flatLift,hz,ht,hb]

include hs hK hu hf in
theorem defect_zero (p : Bool) (v : B) :
    defect p (C.horizontal O p v) (C.product.localGraph u) v (C.base s) = 0 := by
  have hg : C.product.localGraph u (C.base s) = 0 := (C.graph_zero hs).eq_of_nhds
  rw [defect, hg, (C.zeros O hs hK hu hf).1, delta_congr (C.graph_zero hs),sub_zero]
  cases p <;> simp [delta,splitC,NzLean.ComplexGeometry.AssociatedBundle.coeff10,
    NzLean.ComplexGeometry.AssociatedBundle.coeff01]

include hs in
theorem lift_jet (hA : RelativeLift O.A) (hD : Lifting O.D) (v : B) :
    jet ((C.data O).H v) (C.base s) =
      verticalD (C.horizontal O true v) (C.base s,0) +
      verticalD (C.horizontal O false v) (C.base s,0) := by
  have k : ContinuousAt (fun z : E => (C.base s,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  have he : fiber ((C.data O).H v) (C.base s) =ᶠ[𝓝 (0:E)]
      fiber (C.horizontal O true v + C.horizontal O false v) (C.base s) :=
    k.eventually (C.lift_germ O hs v)
  exact (he.fderiv_eq (𝕜 := ℂ)).trans
    ((C.hreg O hs hA hD true v).jet_add (C.hreg O hs hA hD false v))

local instance finiteModel : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E

include hs hK hu hf in
theorem pullback_component (N : FiberConnection P) (p : Bool) (v : B) (σ : B → E) :
    pullbackD p (N.symbol C.product) (C.horizontal O p v)
      (C.product.localGraph u) v σ (C.base s) =
        delta p σ (C.base s) v -
          verticalD (C.horizontal O p v) (C.base s,0) (σ (C.base s)) := by
  have hg : C.product.localGraph u (C.base s) = 0 := (C.graph_zero hs).eq_of_nhds
  rw [pullbackD, C.defect_zero O hs hK hu hf, hg, map_zero,zero_apply,add_zero]

include hs hK hu hf in
/-- The matrix called `chern` in the harmonic metric atlas acts by the
actual pullback operator of Section 2. This holds on every coefficient
field, and does not depend on the auxiliary fiber connection. -/
theorem chern_pullback (hA : RelativeLift O.A) (hD : Lifting O.D)
    (N : FiberConnection P) (v : B) (σ : B → E) :
    pullbackD true (N.symbol C.product) (C.horizontal O true v)
        (C.product.localGraph u) v σ (C.base s) +
    pullbackD false (N.symbol C.product) (C.horizontal O false v)
        (C.product.localGraph u) v σ (C.base s) =
      fderiv ℝ σ (C.base s) v + (C.data O).chern v (C.base s) (σ (C.base s)) := by
  have d : delta true σ (C.base s) v + delta false σ (C.base s) v =
      fderiv ℝ σ (C.base s) v := by
    simp only [delta,splitC,↓reduceIte,Bool.false_eq_true,
      NzLean.ComplexGeometry.AssociatedBundle.coeff10,
      NzLean.ComplexGeometry.AssociatedBundle.coeff01,← smul_add]
    rw [sub_add_add_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [C.pullback_component O hs hK hu hf N, C.pullback_component O hs hK hu hf N]
  simp only [Chart.chern,lin,Pi.neg_apply,C.lift_jet O hs hA hD,neg_apply,
    add_apply]
  rw [← d]
  abel

end Centered

end NonlinearBKNMorphism.HarmonicMetric
