import NonlinearBKNMorphism.Geometry.Correspondence.ThurstonMetric
import NonlinearBKNMorphism.Geometry.Correspondence.GeometricHarmonic

/-!
# Type of the coupling form and the source metric in harmonic charts

The antiholomorphic flatness equation and the reality of the curvature
make the curvature potential invariant under simultaneous rotation.
For the harmonic charts obtained from holomorphic axes the curvature
membership follows from the chart equations, without a separate type
assumption on the coupling form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm B S}

open Coupling.Global Subfibrations
open LocalField TopologicalSpace GeometricData
namespace HarmonicCharts

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Nontrivial F] [FiniteDimensional ℂ F] {U : X → Opens (B × F)} {ι : X → Type*}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (q : HarmonicCharts g H θ θbar U ι)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower


omit [FiniteDimensional ℂ B] in
private theorem rotate_real_curvature
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
    (A : B →ₗ[ℂ] L) (D : B →ₗ⋆[ℂ] L) (k : Submodule ℝ L)
    (hr : ∀ Z ∈ k, Complex.I • Z ∈ k → Z = 0)
    (hc : ∀ a b, ⁅real A D a,real A D b⁆ ∈ k)
    (hd : ∀ a b, ⁅D a,D b⁆ = 0) (a b : B) :
    ⁅real A D (Complex.I • a),real A D (Complex.I • b)⁆ = ⁅real A D a,real A D b⁆ := by
  let V : B → B → L := fun a b =>
    ⁅real A D a,real A D b⁆ - ⁅real A D (Complex.I • a),real A D (Complex.I • b)⁆
  have e (u v : B) : V u v = ⁅A u,A v⁆ + ⁅A u,A v⁆ := by
    unfold V
    rw [real_rotated,real_rotated,smul_lie,lie_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
    change ⁅A u + D u,A v + D v⁆ - -⁅A u - D u,A v - D v⁆ = _
    simp only [add_lie,lie_add,sub_lie,lie_sub,hd]
    abel
  have rot : Complex.I • V a b = V (Complex.I • a) b := by
    rw [e,e,map_smul,smul_lie,smul_add]
  have mem (u v : B) : V u v ∈ k := k.sub_mem (hc _ _) (hc _ _)
  exact (sub_eq_zero.mp (hr _ (mem a b) (rot.symm ▸ mem (Complex.I • a) b))).symm

/-- The real curvatures belong to the same real space as the generators. -/
def RealCurvature : Prop :=
  ∀ x a b, bracket a b ((q.charts x).Γ a) ((q.charts x).Γ b) ∈ (q.charts x).data.k

theorem pure_zero (x : X) (a b : B) :
    ⁅(q.presentation x).D a,(q.presentation x).D b⁆ = 0 := by
  let d := q.charts x
  let p : CoordinatePair (U x) (ι x) := ⟨d.Γ,d.R⟩
  exact p.dbar_flat d.i d.mem (q.tensors x) a b

theorem curvature_invariant (hr : q.RealCurvature) (x : X) (a b : B) :
    let c := q.presentation x
    ⁅real c.A c.D (Complex.I • a),real c.A c.D (Complex.I • b)⁆ =
      ⁅real c.A c.D a,real c.A c.D b⁆ := by
  let d := q.charts x
  apply rotate_real_curvature _ _ (q.presentation x).k (q.presentation x).totallyReal _
    (q.pure_zero x)
  intro u v
  change ⁅real d.data.presentation.A d.data.presentation.D u,
    real d.data.presentation.A d.data.presentation.D v⁆ ∈ embed d.data.k
  rw [d.lift_eq,d.lift_eq,bracket_lie,mem_embed]
  exact hr x u v


variable [FiniteDimensional ℝ B]

theorem potential_invariant (hr : q.RealCurvature) (x : X) (a b : B) :
    bilinear (realPotential q.presentation x) (Complex.I • a) (Complex.I • b) =
      bilinear (realPotential q.presentation x) a b :=
  congrArg (q.presentation x).μ (q.curvature_invariant hr x a b)

theorem coupling_type (hr : q.RealCurvature) :
    TypeEleven (Thurston.split H) q.coupling := by
  intro x v w
  change auxiliaryForm q.presentation x ((inducedJ P H).J x v) ((inducedJ P H).J x w) =
    auxiliaryForm q.presentation x v w
  rw [auxiliary_eval, auxiliary_eval, (inducedJ P H).base, (inducedJ P H).base,
    q.potential_invariant hr]
  have vert (a : RealT B V x) :
      verticalPart P H x ((inducedJ P H).J x a) = P.J x (verticalPart P H x a) := by
    change verticalPart P H x (splitJ P H x a) = _
    rw [splitJ_apply,map_add,verticalPart_vertical,verticalPart_lift,add_zero]
  change g.omegaRel.form x (verticalPart P H x ((inducedJ P H).J x v))
    (verticalPart P H x ((inducedJ P H).J x w)) - _ =
    g.omegaRel.form x (verticalPart P H x v) (verticalPart P H x w) - _
  rw [vert,vert,g.omegaRel.invariant]

/-- A Kähler source metric for the degree in the morphism correspondence. -/
def sourceMetric [CompactSpace X] (hr : q.RealCurvature)
    (b : Subfibrations.Hermitian (baseComplex B S) η) (d : ClosedTwo η) :
    Thurston.Metric H :=
  Thurston.metric q.induces q.smooth q.closed (q.coupling_type hr) b d


variable {m : FiberComoment B V P.f} (c : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
    (hp : m.Parallel H) (he : Equivariant g m) (hl : RelativeLaw g m)
    (hs : PreservesFiberForm g H) (h : ∀ x, (c x).pair.Harmonic)

omit [FiniteDimensional ℝ B] in
theorem realCurvature_of_coordinates :
    (of_coordinates c hp he hl hs h).RealCurvature :=
  fun x a b => (c x).curvature_image hp he (h x) a b

/-- In the geometric construction neither type nor positivity of a
form on the total space needs to be assumed. -/
def sourceMetricOfCoordinates [CompactSpace X]
    (b : Subfibrations.Hermitian (baseComplex B S) η) (d : ClosedTwo η) :
    Thurston.Metric H :=
  (of_coordinates c hp he hl hs h).sourceMetric (realCurvature_of_coordinates c hp he hl hs h) b d

end HarmonicCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian

