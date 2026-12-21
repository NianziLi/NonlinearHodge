import NonlinearBKNMorphism.Geometry.Correspondence.FieldGeometry

/-!
# Real subspaces of admissible Hamiltonian fields

For a comoment defined on a parallel real Lie subbundle, take as k
its smooth sections in the base chart. The horizontal bracket is smooth
and belongs to the same subbundle by the parallelism law. The
fiberwise real form condition implies the corresponding condition for
fields on any saturated open region of the chart.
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

namespace GeometricData

local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

/-- Smooth sections of the actual domain of the comoment over a chart. -/
def localFields (m : FiberComoment B V P.f) (s : S) :
    Submodule ℝ ((y : X) → TangentSpace 𝓘(ℝ,B × V) y) where
  carrier := {Z | m.Admissible Z s}
  zero_mem' := by
    intro y _
    exact ⟨(Bundle.contMDiff_zeroSection ℝ
      (fun x : X => TangentSpace 𝓘(ℝ,B × V) x) y),(m.space _).zero_mem⟩
  add_mem' := by
    intro Z W hZ hW y hy
    exact ⟨(hZ y hy).1.add_section (hW y hy).1,(m.space _).add_mem (hZ y hy).2 (hW y hy).2⟩
  smul_mem' := by
    intro r Z hZ y hy
    exact ⟨(contMDiffAt_const (c := r) (I := 𝓘(ℝ,B × V)) (x := y) (n := ∞)).smul_section
      (hZ y hy).1,(m.space _).smul_mem r (hZ y hy).2⟩

theorem local_parallel (hp : m.Parallel H) (s : S) (a : B) :
    ∀ Z ∈ localFields m s, mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H s a) Z ∈ localFields m s := by
  intro Z hZ y hy
  refine ⟨?_,(hp s a Z hZ y hy).1⟩
  let _ : IsManifold 𝓘(ℝ,B × V) (minSmoothness ℝ 2) X := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
    infer_instance
  let _ : IsManifold 𝓘(ℝ,B × V) ((⊤ : ℕ∞) + 1) X := by simp; infer_instance
  exact (horizontal_smooth (K := H) hy a).mlieBracket_vectorField (hZ y hy).1
    (m := ⊤) (n := ⊤) (by simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance])

/-- A real form in the fibers, expressed on genuine fields along each fiber. -/
def FiberReal (H : RealConnection B V P.f) (m : FiberComoment B V P.f) : Prop :=
  ∀ s, ∀ Z ∈ m.space s, ∀ W ∈ m.space s, (∀ y, W y = (inducedJ P H).J y.val (Z y)) → Z = 0

omit [Nontrivial F] in
theorem local_real (h : FiberReal H m) (s : S) (c : ChartFamily (B × V) X U ι)
    (region : ∀ y, c.Covers y → P.f y ∈ (chartAt B s).source)
    (saturated : ∀ y, c.Covers y → ∀ z, P.f z = P.f y → c.Covers z)
    (Z : (x : X) → TangentSpace 𝓘(ℝ,B × V) x) (hZ : Z ∈ localFields m s)
    (W : (x : X) → TangentSpace 𝓘(ℝ,B × V) x) (hW : W ∈ localFields m s)
    (rot : ∀ y, c.Covers y → W y = (inducedJ P H).J y (Z y)) :
    ∀ y, c.Covers y → Z y = 0 := by
  intro y hy
  have e := h (P.f y) _ (hZ y (region y hy)).2 _ (hW y (region y hy)).2
    (fun z => rot z.val (saturated y hy z.val z.property))
  exact congrFun e ⟨y,rfl⟩

theorem local_member (x : X) (Z : (y : X) → TangentSpace 𝓘(ℝ,B × V) y)
    (h : Z ∈ localFields m (P.f x)) : FiberComoment.along P.f Z (P.f x) ∈ m.space (P.f x) :=
  (h x (mem_chart_source _ _)).2

/-- The equivariance law on the comoment domain, including closure
under brackets. Only fields smooth over the chart are required. -/
def Equivariant (g : FiberwiseKahlerMetric P) (m : FiberComoment B V P.f) : Prop :=
  ∀ s Z (hZ : m.Admissible Z s) W (hW : m.Admissible W s) x
    (hx : P.f x ∈ (chartAt B s).source),
    ∃ h : FiberComoment.along P.f (mlieBracket 𝓘(ℝ,B × V) Z W) (P.f x) ∈ m.space (P.f x),
      m.μ x ⟨_,h⟩ = g.omegaRel.form x (fiberValue m Z x (hZ x hx).2)
        (fiberValue m W x (hW x hx).2)

/-- Restricted-domain case of the comoment assumption. No separate
space of local fields, bracket-invariance test for it, or total
reality test for its coordinate image occurs as input. -/
def of_domain (hp : m.Parallel H) (he : Equivariant g m) (hr : FiberReal H m)
    (charts : ChartFamily (B × V) X U ι)
    (covers : ∀ y, P.f y = P.f x → charts.Covers y)
    (region : ∀ y, charts.Covers y → P.f y ∈ (chartAt B (P.f x)).source)
    (saturated : ∀ y, charts.Covers y → ∀ z, P.f z = P.f y → charts.Covers z)
    (i : ι) (t : B × F) (ht : t ∈ U) (point : charts.p i t = x)
    (frame : P.T10 x ≃ₗ[ℂ] F)
    (vert : ∀ v, D (B × V) (B × F) (charts.p i).symm x
      (realVertical P x v).val = (0,frame v))
    (hol : ∀ j t, t ∈ U → ∀ v : F,
      D (B × F) (B × V) (charts.p j) t (0,Complex.I • v) =
        (inducedJ P H).J (charts.p j t) (D (B × F) (B × V) (charts.p j) t (0,v)))
    (Γ R : B →ₗ[ℝ] (ι → functions U))
    (lift : ∀ b, charts.Related (horizontalAxis H (P.f x) (axisCoord (P.f x) b)) b (Γ b))
    (field : ∀ b, charts.Related (realGenerator θ θbar (P.f x) (axisCoord (P.f x) b)) 0 (R b))
    (adapted : ∀ b, m.Admissible (realGenerator θ θbar (P.f x) b) (P.f x))
    (curv : ∀ a b, FiberComoment.along P.f (curvatureAxis H (P.f x) a b) (P.f x) ∈
      m.space (P.f x)) :
    GeometricData g H θ θbar m x U ι where
  charts := charts
  covers := covers
  i := i
  t := t
  mem := ht
  point := point
  frame := frame
  vertical := vert
  hol := hol
  Γ := Γ
  horizontal := lift
  R := R
  generator := field
  k := localFields m (P.f x)
  totallyReal := local_real hr _ charts region saturated
  belongs _ := adapted _
  parallel := local_parallel hp _
  member := local_member x
  closed Z hZ W hW := (he (P.f x) Z hZ W hW x (mem_chart_source _ _)).choose
  curvature := curv
  equivariant Z hZ W hW := (he (P.f x) Z hZ W hW x (mem_chart_source _ _)).choose_spec

end GeometricData

end NonlinearBKNMorphism.Graphs.Hamiltonian
