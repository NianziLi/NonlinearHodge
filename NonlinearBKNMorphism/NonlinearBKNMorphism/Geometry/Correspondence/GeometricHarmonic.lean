import NonlinearBKNMorphism.Geometry.Correspondence.CoordinatePair
import NonlinearBKNMorphism.Geometry.Correspondence.ComomentReality
import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicCharts

/-!
# Harmonic charts from the geometric fields

The full curvature equations force the curvature of the original
connection to be a section of the comoment domain. The coordinate
atlas and the harmonic equations are specified before any choice of
Hamiltonian presentation or test on the curvature domain.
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

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AdaptedCoordinates

open GeometricData

local notation "TM" => (fun y : X => TangentSpace 𝓘(ℝ,B × V) y)
local notation "IX" => 𝓘(ℝ,B × V)

variable (c : AdaptedCoordinates (P := P) H x U ι) {m : FiberComoment B V P.f}


variable [CompleteSpace (B × F)] [CompleteSpace (B × V)]

theorem closed (he : Equivariant g m) (Z : (y : X) → TM y) (hZ : Z ∈ c.admissibleHol m)
    (W : (y : X) → TM y) (hW : W ∈ c.admissibleHol m) :
    mlieBracket IX Z W ∈ c.admissibleHol m := by
  obtain ⟨hZ,R,hR⟩ := hZ
  obtain ⟨hW,T,hT⟩ := hW
  refine ⟨?_,_,hR.lie hT⟩
  intro y hy
  refine ⟨?_,(he _ Z hZ W hW y hy).choose⟩
  let _ : IsManifold IX (minSmoothness ℝ 2) X := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
    infer_instance
  let _ : IsManifold IX ((⊤ : ℕ∞) + 1) X := by simp; infer_instance
  exact (hZ y hy).1.mlieBracket_vectorField (hW y hy).1
    (m := ⊤) (n := ⊤) (by simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance])

theorem total_image (he : Equivariant g m) :
    ∀ Z ∈ c.charts.image (c.admissibleHol m),
      Complex.I • Z ∈ c.charts.image (c.admissibleHol m) → Z = 0 := by
  rintro Z ⟨R,hR,h⟩ ⟨T,hT,k⟩
  have hh := c.total he R hR T hT (by
    rintro _ ⟨i,t,ht,rfl⟩
    rw [← h i t ht,← k i t ht]
    exact c.hol i t ht _)
  funext i
  apply functions_ext
  intro t ht
  have hv := h.read i ht
  rw [hh _ (c.charts.covers i ht)] at hv
  change D (B × V) (B × F) (c.charts.p i).symm (c.charts.p i t) (0 : B × V) = _ at hv
  rw [map_zero] at hv
  exact congrArg Prod.snd hv.symm

end AdaptedCoordinates

open GeometricData

/-- A local adapted chart family and the holomorphicity conditions
for the two given families of vector fields. -/
structure HolomorphicAxes (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) (x : X) (U : Opens (B × F)) (ι : Type j) where
  coordinates : AdaptedCoordinates (P := P) H x U ι
  horizontal : coordinates.charts.RelativeHol (lifts (P := P) H (P.f x))
  vertical : coordinates.charts.RelativeHol (generators θ θbar (P.f x))
  adapted : ∀ b, m.Admissible (realGenerator θ θbar (P.f x) b) (P.f x)

namespace HolomorphicAxes

variable {m : FiberComoment B V P.f} (d : HolomorphicAxes H θ θbar m x U ι)

def pair : CoordinatePair U ι :=
  let h := unique_coefficients (m := m) (P.f x) d.coordinates.charts d.coordinates.region
    d.adapted d.horizontal d.vertical d.coordinates.adapt
  ⟨h.1.exists.choose,h.2.exists.choose⟩

theorem lift (a : B) : d.coordinates.charts.Related (horizontalAxis H (P.f x)
    (axisCoord (P.f x) a)) a (d.pair.Γ a) :=
  (unique_coefficients (m := m) (P.f x) d.coordinates.charts d.coordinates.region
    d.adapted d.horizontal d.vertical d.coordinates.adapt).1.exists.choose_spec a

theorem gen (a : B) : d.coordinates.charts.Related (realGenerator θ θbar (P.f x)
    (axisCoord (P.f x) a)) 0 (d.pair.R a) :=
  (unique_coefficients (m := m) (P.f x) d.coordinates.charts d.coordinates.region
    d.adapted d.horizontal d.vertical d.coordinates.adapt).2.exists.choose_spec a

variable [Nontrivial F] [FiniteDimensional ℂ F]

theorem curvature_image (hp : m.Parallel H) (he : Equivariant g m) (h : d.pair.Harmonic)
    (a b : B) : bracket a b (d.pair.Γ a) (d.pair.Γ b) ∈
      d.coordinates.charts.image (d.coordinates.admissibleHol m) := by
  let c := d.coordinates
  exact d.pair.curvature_mem c.index c.mem h (c.total_image he)
    (fun _ hr _ hs => ChartFamily.image_closed hr hs (c.closed he))
    (fun v _ hZ => (d.lift v).preserves (c.preserves hp d.pair.Γ d.lift _) hZ)
    (fun v => ⟨_,⟨d.adapted _,_,d.gen v⟩,d.gen v⟩) a b

/-- Curvature values of the actual real connection are in the
comoment domain along the entire fiber. -/
theorem curvature (hp : m.Parallel H) (he : Equivariant g m) (h : d.pair.Harmonic)
    (a b : B) : FiberComoment.along P.f (curvatureAxis H (P.f x) a b) (P.f x) ∈
      m.space (P.f x) := by
  let c := d.coordinates
  let u := baseAxis (P.f x) a (P.f x)
  let v := baseAxis (P.f x) b (P.f x)
  have hu : axisCoord (P.f x) u = a := axis_derivative _ _ (mem_chart_source _ _) a
  have hv : axisCoord (P.f x) v = b := axis_derivative _ _ (mem_chart_source _ _) b
  obtain ⟨Z,hZ,hR⟩ := d.curvature_image hp he h u v
  have k := (d.lift u).lie (d.lift v)
  rw [hu,hv] at k
  have hz : FiberComoment.along P.f (curvatureAxis H (P.f x) a b) (P.f x) =
      FiberComoment.along P.f Z (P.f x) := by
    funext y
    have hy := c.covers y.val y.property
    exact (k.recovered (b := 0) c.index c.mem hy).symm.trans (hR.recovered c.index c.mem hy)
  rw [hz]
  exact local_member _ _ hZ.1

def geometric (hp : m.Parallel H) (he : Equivariant g m) (h : d.pair.Harmonic) :
    GeometricData g H θ θbar m x U ι :=
  d.coordinates.from_comoment hp he d.horizontal d.vertical d.adapted (d.curvature hp he h)

theorem coefficients (hp : m.Parallel H) (he : Equivariant g m) (h : d.pair.Harmonic)
    (i : ι) : (d.geometric hp he h).data.coefficients i = d.pair.coefficients i := rfl

end HolomorphicAxes

/-- Chart construction using the real connection, the given fields
and the geometric comoment hypotheses. -/
def HarmonicCharts.of_coordinates [Nontrivial F] [FiniteDimensional ℂ F]
    {W : X → Opens (B × F)} {J : X → Type j}
    {m : FiberComoment B V P.f} (q : (x : X) → HolomorphicAxes H θ θbar m x (W x) (J x))
    (hp : m.Parallel H) (he : Equivariant g m)
    (hl : RelativeLaw g m) (hs : PreservesFiberForm g H)
    (h : ∀ x, (q x).pair.Harmonic) : HarmonicCharts g H θ θbar W J where
  moment := m
  charts x := (q x).geometric hp he (h x)
  vertical := hl
  parallel := hp
  preserves := hs
  tensors x i t ht a b := by
    rw [(q x).coefficients]
    exact h x i t ht a b

end NonlinearBKNMorphism.Graphs.Hamiltonian
