import NonlinearBKNMorphism.Geometry.Correspondence.FieldRecovery
import NonlinearBKNMorphism.Geometry.Correspondence.FieldPresentation
import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureAction

/-!
# Hamiltonian data in actual product charts

The real Lie subspace is given on the total space. Its image in local
coefficients is determined by compatibility with the charts. The
comoment domain is the inverse image of its actual domain on the fiber.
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
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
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

attribute [local instance 100] LieRing.ofAssociativeRing



variable {m : FiberComoment B V P.f}

local notation "TM" => (fun y : X => TangentSpace 𝓘(ℝ,B × V) y)
local notation "IX" => 𝓘(ℝ,B × V)

/-- The real generator recovered from the given Higgs pair. -/
def intrinsic (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (x : X) (b : B) : P.T10 x :=
  (2 : ℂ)⁻¹ • (θ.field x b - θbar x (baseBar b))

def realGenerator (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) (r : S) (b : B)
    (y : X) : TangentSpace 𝓘(ℝ,B × V) y :=
  (realVertical P y (intrinsic θ θbar y (baseAxis r b (P.f y)))).val

theorem intrinsic_parts (x : X) (b : B) :
    θ.field x b = intrinsic θ θbar x b - Complex.I • intrinsic θ θbar x (Complex.I • b) ∧
    θbar x (baseBar b) = -intrinsic θ θbar x b - Complex.I • intrinsic θ θbar x (Complex.I • b) := by
  simp only [intrinsic,map_smulₛₗ,RingHom.id_apply,Complex.conj_I,neg_smul,map_neg]
  rw [smul_comm Complex.I ((2 : ℂ)⁻¹)]
  simp only [smul_sub,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul]
  constructor <;> module

def fiberValue (m : FiberComoment B V P.f)
    (R : (y : X) → TangentSpace 𝓘(ℝ,B × V) y) (x : X)
    (h : FiberComoment.along P.f R (P.f x) ∈ m.space (P.f x)) :
    verticalSpace B V P.f x :=
  ⟨R x,m.vertical (P.f x) _ h ⟨x,rfl⟩⟩

/-- The geometric hypotheses use fields on X, their bracket on X,
and the comoment on the actual fiber through x. -/
structure GeometricData (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) (x : X) (U : Opens (B × F)) (ι : Type j) where
  charts : ChartFamily (B × V) X U ι
  covers : ∀ y, P.f y = P.f x → charts.Covers y
  i : ι
  t : B × F
  mem : t ∈ U
  point : charts.p i t = x
  frame : P.T10 x ≃ₗ[ℂ] F
  vertical : ∀ v, D (B × V) (B × F) (charts.p i).symm x
    (realVertical P x v).val = (0,frame v)
  hol : ∀ j t, t ∈ U → ∀ v : F,
    D (B × F) (B × V) (charts.p j) t (0,Complex.I • v) =
      (inducedJ P H).J (charts.p j t) (D (B × F) (B × V) (charts.p j) t (0,v))
  Γ : B →ₗ[ℝ] (ι → functions U)
  horizontal : ∀ b, charts.Related
    (horizontalAxis H (P.f x) (axisCoord (P.f x) b)) b (Γ b)
  R : B →ₗ[ℝ] (ι → functions U)
  generator : ∀ b, charts.Related
    (realGenerator θ θbar (P.f x) (axisCoord (P.f x) b)) 0 (R b)
  k : Submodule ℝ ((y : X) → TangentSpace 𝓘(ℝ,B × V) y)
  totallyReal : ∀ Z ∈ k, ∀ W ∈ k, (∀ y, charts.Covers y →
    W y = (inducedJ P H).J y (Z y)) → ∀ y, charts.Covers y → Z y = 0
  belongs : ∀ b, realGenerator θ θbar (P.f x) (axisCoord (P.f x) b) ∈ k
  parallel : ∀ b Z, Z ∈ k →
    mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H (P.f x) b) Z ∈ k
  member : ∀ Z ∈ k, FiberComoment.along P.f Z (P.f x) ∈ m.space (P.f x)
  closed : ∀ Z ∈ k, ∀ W ∈ k, FiberComoment.along P.f
    (mlieBracket 𝓘(ℝ,B × V) Z W) (P.f x) ∈ m.space (P.f x)
  curvature : ∀ a b, FiberComoment.along P.f
    (curvatureAxis H (P.f x) a b) (P.f x) ∈ m.space (P.f x)
  equivariant : ∀ Z (hZ : Z ∈ k) W (hW : W ∈ k),
    m.μ x ⟨_,closed Z hZ W hW⟩ =
      g.omegaRel.form x (fiberValue m Z x (member Z hZ)) (fiberValue m W x (member W hW))

namespace GeometricData

variable (d : GeometricData g H θ θbar m x U ι)

def differential : RealT B V x ≃ₗ[ℝ] B × F where
  toFun := D (B × V) (B × F) (d.charts.p d.i).symm x
  invFun := D (B × F) (B × V) (d.charts.p d.i) d.t
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by
    have h := d.charts.dp_dq d.mem d.i v
    rw [d.point] at h
    exact h
  right_inv v := by
    have h := d.charts.dq_dp d.mem d.i v
    rw [d.point] at h
    exact h

omit [T2Space S] [SecondCountableTopology S] in
theorem center_axis (r : S) (b : B) : baseAxis r (axisCoord r b) r = b := by
  let _ := realBaseSmooth B S
  have h := anchor_at (chartAt B r) r (mem_chart_source _ _)
    contMDiffOn_chart contMDiffOn_chart_symm
  exact DFunLike.congr_fun h b

omit [Nontrivial F] in
theorem read {Z : ι → functions U} {R : (y : X) → TangentSpace 𝓘(ℝ,B × V) y} {a : B}
    (h : d.charts.Related R a Z) : d.differential (R x) = (a,(Z d.i).val d.t) := by
  have he := h.read d.i d.mem
  rw [d.point] at he
  exact he

omit [Nontrivial F] in
theorem read_generator (b : B) :
    d.frame (intrinsic θ θbar x b) = (d.R b d.i).val d.t := by
  have h := d.read (d.generator b)
  change D (B × V) (B × F) (d.charts.p d.i).symm x
    (realVertical P x (intrinsic θ θbar x (baseAxis (P.f x) (axisCoord (P.f x) b) (P.f x)))).val =
      (0,(d.R b d.i).val d.t) at h
  rw [center_axis,d.vertical] at h
  exact congrArg Prod.snd h

omit [Nontrivial F] in
theorem total : ∀ Z ∈ d.charts.image d.k, Complex.I • Z ∈ d.charts.image d.k → Z = 0 := by
  rintro Z ⟨R,hR,h⟩ ⟨T,hT,k⟩
  have hh := d.totallyReal R hR T hT (by
    rintro _ ⟨i,t,ht,rfl⟩
    rw [← h i t ht,← k i t ht]
    exact d.hol i t ht _)
  funext i
  apply functions_ext
  intro t ht
  have he := h.read i ht
  rw [hh _ (d.charts.covers i ht)] at he
  change D (B × V) (B × F) (d.charts.p i).symm (d.charts.p i t) (0 : B × V) = _ at he
  rw [map_zero] at he
  exact congrArg Prod.snd he.symm

end GeometricData

end NonlinearBKNMorphism.Graphs.Hamiltonian
