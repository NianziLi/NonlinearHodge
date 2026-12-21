import NonlinearBKNMorphism.Geometry.Correspondence.TotalExterior
import NonlinearBKNMorphism.Geometry.Correspondence.FamilyPrime

/-!
# The conjugate energy identity before harmonicity

The primitive comes from the ambient comoment, and its derivative
is pulled back by the smooth map to the total space. The normal
projection subtracts the tangential pairing. Neither compactness
nor a closed total-space extension is required.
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

local instance familyConjBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance familyConjBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance familyConjBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance familyConjMeasV : MeasurableSpace V := borel V
local instance familyConjMeasY : MeasurableSpace Y := borel Y
local instance familyConjBorelV : BorelSpace V := ⟨rfl⟩
local instance familyConjBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

open SmoothMorphism Transgression

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {T : Type t} [TopologicalSpace T] [ChartedSpace D T]

set_option maxHeartbeats 900000


namespace GeneratorAction

variable (a : GeneratorAction g H θ θbar m)
    (hl : RelativeLaw g m) (hp : m.Parallel H)
    (M : HolomorphicLift (inducedJ P H) D T)
    (F : ImmersedFamily (inducedJ P H) D T)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar a.conjugate
local notation "J₀" => F.jet θ₀ H₀ (verticalModel g)
local notation "J₁" => M.jet θ₀ H₀ (verticalModel g)
local notation "α₀" => totalAlpha a.presentation
local notation "δ₀" => (fun x b => BundleDirection.inModel
  (Presentation.direction (a.presentation x) b) (verticalModel g x))
local notation "dA" => derivativeOne α₀

def familyAlpha (u : T → X) (x : T) : D →L[ℝ] ℝ :=
  (α₀ (u x)).comp (Global.D D (B × V) u x)

include hl in
theorem family_primitive {u : T → X} (hu : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B × V) ∞ u) :
    PrimitiveOf (a.familyAlpha (D := D) u) (pullTwo D u dA) :=
  PrimitiveOf.pull (totalAlpha_primitive a.presentation a.action a.conjugate (hl.canonical H)) hu

theorem coefficients (x : T) (v : D) :
    let c := ((J₁) x).op.atVector v
    c = (δ₀ (M.u x) (M.π x v)).coefficients c.p c.q := by
  have h := lift_components (θ := θ) M a.conjugate g x v
  let z := M.u x
  let r := M.π x v
  have ht := (a.presentation z).field r
  have hb := (a.presentation z).conjugate_field r
  rw [(a.presentation z).adapted r] at ht
  rw [(a.presentation z).conjugate r] at hb
  let c := ((J₁) x).op.atVector v
  let d := δ₀ z r
  have t : c.t = d.ev d.theta := h.1.trans (congrArg (fiberCoordinates (verticalModel g z)) ht)
  have b : c.b = d.ev d.thetaBar := h.2.trans (congrArg (fiberCoordinates (verticalModel g z)) hb)
  change c = ⟨c.p,c.q,d.ev d.theta,d.ev d.thetaBar⟩
  rw [← t,← b]

include hl hp in
theorem lift_exterior (x : T) (v : D) :
    let c := ((J₁) x).op.atVector v
    Global.val (pullTwo D M.u dA) x ![v,Complex.I • v] =
      (δ₀ (M.u x) (M.π x v)).dAlpha c.p c.q := by
  let z := M.u x
  let r := M.π x v
  let c := ((J₁) x).op.atVector v
  let d := δ₀ z r
  let w := Complex.I • v
  let K := (H₀).unshift (inducedJ P H) θ₀
  let e := verticalModel g
  let k := inChart a.presentation (chartAt B (P.f z))
  have par := a.action.localParallel a.conjugate (hl.canonical H) hp (connectionTwo_induces g H)
  obtain ⟨δ,tx,ty⟩ := (par z).tests (mem_chart_source _ _) contMDiffOn_chart contMDiffOn_chart_symm
    a.conjugate (e z) r r (Complex.I • r) (chart_inverse_id _ _) (chart_inverse_id _ _)
  have lhs : Global.val (pullTwo D M.u dA) x ![v,w] =
      mvfderiv 𝓘(ℝ,B × V) (fun y => k y (Complex.I • r)) z (M.du x v) -
      mvfderiv 𝓘(ℝ,B × V) (fun y => k y r) z (M.du x w) := by
    rw [val_pull]
    have h := a.exterior hl hp z (M.du x v) (M.du x w)
    have p (t : D) : Global.D (B × V) B P.f z (M.du x t) = M.π x t := M.project x t
    dsimp only at h
    rw [p,p,show M.π x w = Complex.I • r from map_smul _ _ _] at h
    exact h
  have split (t : D) : M.du x t = (M.derivative K x t).val + K.lift z (M.π x t) := by
    rw [M.derivative_val,sub_add_cancel]
  dsimp only
  rw [lhs,split v,split w,map_add,map_add,tx.vertical,tx.parallel,
    show M.π x w = Complex.I • r from map_smul _ _ _,ty.vertical,ty.parallel]
  have h₀ : (e z).toEuclidean (M.derivative K x v) = c.p + c.q :=
    (((J₁) x).real_part v).symm
  have h₁ : (e z).toEuclidean (M.derivative K x w) = Complex.I • (c.p - c.q) :=
    (TypeParts.rotate ((J₁) x).A v).symm
  rw [h₀,h₁]
  unfold Direction.dAlpha Direction.xDerivative Direction.yDerivative
    Transgression.symp Transgression.alongX Transgression.alongY
  abel

include hl hp in
/-- The zero relative tangent case allows arbitrary ramification. -/
theorem lift_conjugate (x : T) (v : D) :
    let c := ((J₁) x).op.atVector v
    c.conjugateEnergy - c.energy =
      -2 * Global.val (pullTwo D M.u dA) x ![v,Complex.I • v] +
      2 * a.difference (M.u x) (M.π x v) := by
  let c := ((J₁) x).op.atVector v
  let d := δ₀ (M.u x) (M.π x v)
  dsimp only
  rw [a.lift_exterior hl hp M x v,a.difference_eq]
  exact (congrArg (fun y => y.conjugateEnergy - y.energy) (a.coefficients M x v)).trans
    (d.dc_identity c.p c.q)

include hl hp in
/-- Theorem 5.34 on a single real source direction. -/
theorem immersed_conjugate (x : T) (v : D) :
    let c := ((J₀) x).op.atVector v
    let Z := ((J₀) x).tangent
    (c.normal Z).conjugateEnergy - (c.normal Z).energy =
      -2 * Global.val (pullTwo D F.u dA) x ![v,Complex.I • v] +
      2 * a.difference (F.u x) (F.π x v) - (c.proj Z).pairing := by
  have h := a.lift_conjugate hl hp (forgetTangent F) x v
  dsimp only at h ⊢
  rw [forgetTangent_components] at h
  rw [Components.normal_anomaly]
  exact congrArg (· - ((((J₀) x).op.atVector v).proj ((J₀) x).tangent).pairing) h

include hl hp in
/-- The contracted identity in an arbitrary frame. -/
theorem immersed_conjugate_trace {n : ℕ} (fr : T → Module.Basis (Fin n) ℂ D) (x : T) :
    let C := Frame.sampled (fun y => RelativeJet.op ((J₀) y)) fr
    let Z := fun y => RelativeJet.tangent ((J₀) y)
    let N := Frame.normal C Z
    Frame.conjugate N x - Frame.energy N x =
      -2 * contraction (fr x) (fun v w => Global.val (pullTwo D F.u dA) x ![v,w]) +
      2 * (∑ i, a.difference (F.u x) (F.π x (fr x i))) - Frame.anomaly C Z x := by
  dsimp only
  unfold Frame.conjugate Frame.energy contraction Frame.anomaly
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => a.immersed_conjugate hl hp F x (fr x i))

end GeneratorAction
end NonlinearBKNMorphism.Graphs.Hamiltonian
