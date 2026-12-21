import NonlinearBKNMorphism.Geometry.Correspondence.RealPrimeIdentity

/-!
# The mixed curvature in the prime energy identity

Compute the bracket of the shifted lifts before subtracting the two
pseudocurvatures. On the whole central fiber its real part agrees with
the curvature and the commutator of the two real generators. This
identifies the argument of the comoment without applying it to the
individual mixed terms.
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

local instance mixedPrimeBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance mixedPrimeBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance mixedPrimeBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance mixedPrimeMeasV : MeasurableSpace V := borel V
local instance mixedPrimeMeasY : MeasurableSpace Y := borel Y
local instance mixedPrimeBorelV : BorelSpace V := ⟨rfl⟩
local instance mixedPrimeBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


open SmoothMorphism Transgression
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

variable {U : Opens (B × V)} {ι : Type v} {x : X}

namespace CoordinatePair
variable (c : CoordinatePair U ι)

/-- Real diagonal of the mixed curvature after subtraction of
the two mixed pseudocurvatures. -/
def mixedDifference (a : B) : fields U ι :=
  diag (⁅c.T true a,c.T false a⁆ - ⁅c.A a,c.ψ a⁆ - ⁅c.φ a,c.D a⁆)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V]

theorem mixed_decomposition (a : B) :
    c.mixedDifference a = diag ⁅c.A a,c.D a⁆ + diag ⁅c.φ a,c.ψ a⁆ := by
  rw [mixedDifference,← diag_add]
  congr 1
  simp only [T,ite_true,Bool.false_eq_true,ite_false,add_lie,lie_add]
  abel

theorem horizontal_diag (a : B) :
    diag ⁅c.A a,c.D a⁆ = includeVertical U ι
      (bracket a (Complex.I • a) (c.Γ a) (c.Γ (Complex.I • a))) := by
  rw [← bracket_real_lifts,← real_rotated]
  change ⁅c.A a + c.D a, c.A (Complex.I • a) + c.D (Complex.I • a)⁆ = _
  rw [A,D,sum_parts,sum_parts]
  exact bracket_lie a (Complex.I • a) (c.Γ a) (c.Γ (Complex.I • a))

theorem vertical_diag (a : B) :
    diag ⁅c.φ a,c.ψ a⁆ = includeVertical U ι
      ((4 : ℝ) • bracket 0 0 (c.R a) (c.R (-(Complex.I • a)))) := by
  let E := includeVertical U ι
  let X₀ := E (c.R a)
  let Y₀ := E (c.R (-(Complex.I • a)))
  have hφ : c.φ a = X₀ + Complex.I • Y₀ := by
    change E (c.R a - Complex.I • c.R (Complex.I • a)) = _
    rw [map_sub,map_smul]
    simp only [Y₀,X₀,map_neg,smul_neg,sub_eq_add_neg]
  have hψ : c.ψ a = -X₀ + Complex.I • Y₀ := by
    change E (-(c.R a + Complex.I • c.R (Complex.I • a))) = _
    rw [map_neg,map_add,map_smul]
    simp only [Y₀,X₀,map_neg,smul_neg,neg_add]
  have h : ⁅X₀,Y₀⁆ = E (bracket 0 0 (c.R a) (c.R (-(Complex.I • a)))) :=
    bracket_lie 0 0 (c.R a) (c.R (-(Complex.I • a)))
  rw [hφ,hψ,diag_theta_bracket,h]
  generalize bracket 0 0 (c.R a) (c.R (-(Complex.I • a))) = z
  change E z + E z + (E z + E z) = E _
  rw [show (4 : ℝ) • z = z + z + (z + z) by module,map_add,map_add]

end CoordinatePair

namespace HolomorphicAxes
variable (d : HolomorphicAxes H θ θbar m x U ι)

/-- Recover a vertical coordinate vector on the entire fiber. Only the
vertical coefficients are read, so this also works in relative dimension zero. -/
def verticalAlong (z : fields U ι) (y : {y : X // P.f y = P.f x}) : B × V :=
  let h := d.coordinates.covers y.val y.property
  let i := h.choose
  let t := h.choose_spec.choose
  D (B × V) (B × V) (d.coordinates.charts.p i) t (0,(parts z i).val t)

theorem verticalAlong_eq {Z : ι → functions U} {R : (y : X) → RealT B V y}
    (h : d.coordinates.charts.Related R 0 Z) :
    d.verticalAlong (includeVertical U ι Z) = FiberComoment.along P.f R (P.f x) := by
  funext y
  let q := d.coordinates.covers y.val y.property
  let i := q.choose
  let t := q.choose_spec.choose
  have e : t ∈ U ∧ d.coordinates.charts.p i t = y.val := q.choose_spec.choose_spec
  change D (B × V) (B × V) (d.coordinates.charts.p i) t
    (0,(parts (projectable 0 0 Z) i).val t) = R y.val
  rw [parts_projectable,h i t e.1,e.2]

omit [T2Space S] [SecondCountableTopology S] in
private theorem center_axis_coord (s : S) (a : B) : axisCoord s a = a :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) a

theorem difference_real (a : B) :
    d.verticalAlong (d.pair.mixedDifference a) =
      FiberComoment.along P.f (curvatureAxis H (P.f x) a (Complex.I • a)) (P.f x) +
      (4 : ℝ) • FiberComoment.along P.f (thetaCommutator θ θbar (P.f x) a) (P.f x) := by
  rw [CoordinatePair.mixed_decomposition,CoordinatePair.horizontal_diag,
    CoordinatePair.vertical_diag,← map_add]
  have v (b : B) : d.coordinates.charts.Related (realGenerator θ θbar (P.f x) b) 0
      (d.pair.R b) := by simpa only [center_axis_coord] using d.gen b
  have h := ((d.lift_axis a).lie (d.lift_axis (Complex.I • a))).add
    (((v a).lie (v (-(Complex.I • a)))).smul (4 : ℝ))
  rw [smul_zero,add_zero] at h
  exact d.verticalAlong_eq h

end HolomorphicAxes

namespace RelativePair
variable [PreconnectedSpace Y] (r : RelativePair H θ θbar)
    (hD : FiberDomain θ θbar m) (he : Equivariant g m) (hd : CurvatureInDomain H m)

def mixedField (x : X) (a : B) : {y : X // P.f y = P.f x} → B × V :=
  let d := (r.axes hD).2.2 x
  d.verticalAlong (d.pair.mixedDifference a)

include he hd in
theorem mixed_mem (x : X) (a : B) : r.mixedField hD x a ∈ m.space (P.f x) := by
  unfold mixedField
  rw [HolomorphicAxes.difference_real]
  exact (m.space _).add_mem (hd _ _ _)
    ((m.space _).smul_mem _ (hD.theta_bracket_norm r.conjugate he H x a).1)

def mixedMoment (x : X) (a : B) : ℝ :=
  m.μ x ⟨r.mixedField hD x a,r.mixed_mem hD he hd x a⟩

theorem mixed_moment (x : X) (a : B) : r.mixedMoment hD he hd x a =
    m.value (curvatureAxis H (P.f x) a (Complex.I • a)) x +
    4 * m.value (thetaCommutator θ θbar (P.f x) a) x := by
  have h := (hD.theta_bracket_norm r.conjugate he H x a).1
  rw [FiberComoment.value_eq _ _ (hd _ _ _),FiberComoment.value_eq _ _ h,← smul_eq_mul,
    ← map_smul,← map_add]
  apply congrArg (m.μ x)
  apply Subtype.ext
  exact ((r.axes hD).2.2 x).difference_real a

end RelativePair

namespace AdaptedCoordinates.RealFormData
variable [ConnectedSpace Y] (r : RealFormData P θ)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (hm : r.InDomain m)
    (hl : RelativeLaw g m) (he : Equivariant g m)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (hcurv : CurvatureInDomain H m)

include hl ind ho hc in
/-- The mixed form of Theorem 4.13. No preservation or parallelism
hypotheses are needed. -/
theorem mixed_prime :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ BaseCorrection (P := P) H m Ω ζ ∧
      ∀ (u : SmoothSection B V P.f) {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B) (s : S),
        let e := fun t => fiberEquiv (verticalModel g (u.map t))
        let c := sectionComponents P u (RealConnection.quotientPartial P H)
          (RealConnection.quotientDbar P H) θ r.conjugate fr e
        Frame.prime c s - Frame.doublePrime c s =
          contraction (fr s) (sectionForm u (fun y => bilinear (Global.val Ω y)) s) +
            (∑ i, (r.relative ha hd).mixedMoment (r.domain hm) he hcurv (u.map s) (fr s i)) -
          contraction (fr s) (fun v w => Global.val ζ s ![v,w]) := by
  obtain ⟨ζ,⟨hs,hζ,h⟩,_⟩ := r.real_prime hm hl he ind ho hc hcurv
  refine ⟨ζ,⟨hs,hζ,?_⟩,fun η hη => hη.2.1.unique hζ⟩
  intro u n fr s
  simp_rw [RelativePair.mixed_moment,u.right]
  exact h u fr s

end AdaptedCoordinates.RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian
