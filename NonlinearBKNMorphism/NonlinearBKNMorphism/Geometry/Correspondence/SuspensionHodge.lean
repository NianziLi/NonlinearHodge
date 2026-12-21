import NonlinearBKNMorphism.Geometry.Correspondence.MorphismAll
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection
import NonlinearBKNMorphism.Geometry.Correspondence.RationalMonodromy
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# The degree-zero correspondence on path suspensions

Fix harmonic reductions of the two flat monodromy bundles. Their
total connections are the connections of the path quotients. The
coupling forms and their vanishing corrections are consequences of
the geometric equations of the reductions.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w
local instance comparisonReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance comparisonTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance comparisonManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _
local instance comparisonConnected (K : KahlerBase.{u}) : ConnectedSpace K.S.carrier :=
  K.connected

attribute [local instance] chartsModule chartsTower
set_option maxHeartbeats 1200000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    [Nonempty L.Y.carrier]

abbrev monodromyBundle := (atlas K).bundle L (surjective K)

local notation "P" => monodromyBundle L
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "B" => K.S.model

/-- The geometric data on the suspension whose flat connection is the
original monodromy connection. -/
structure Reduction where
  model : Type u
  [norm : NormedAddCommGroup model]
  [complex : NormedSpace ℂ model]
  [finite : FiniteDimensional ℂ model]
  H : RealConnection B L.Y.model (P).f
  g : FiberwiseKahlerMetric P
  θ : AlmostHiggsField P
  θbar : (x : X) → antiSpace B →ₗ[ℂ] (P).T10 x
  charts : UnifiedCharts.{u,u,u,u,v} g H θ θbar model
  total : totalConnection P H θ θbar charts.conjugate = realConnection L

attribute [instance] Reduction.norm Reduction.complex Reduction.finite

variable {L} {M : ReductiveOfKahlerType K} [Nonempty M.Y.carrier]
    (c : Reduction.{u,v} L) (d : Reduction.{u,w} M)

local notation "Q" => monodromyBundle M
local notation "D₁" => shiftedHorizontal P c.H c.θ c.θbar c.charts.conjugate
local notation "D₂" => shiftedHorizontal Q d.H d.θ d.θbar d.charts.conjugate

theorem Reduction.lifts : D₁ = (atlas K).connection L (surjective K) := by
  unfold shiftedHorizontal
  rw [c.total]
  exact (atlas K).horizontal_eq L (surjective K)

def Reduction.flatMaps : FlatMaps L M ≃
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro F
    simp only [Equiv.refl_apply, c.lifts, d.lifts])

local instance comparisonMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance comparisonBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance comparisonSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance comparisonBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩
local instance quotientMeasurable (L : ReductiveOfKahlerType K) :
    MeasurableSpace ((atlas K).Space L) := borel _
local instance quotientBorel (L : ReductiveOfKahlerType K) :
    BorelSpace ((atlas K).Space L) := ⟨rfl⟩

variable (h : (x : (atlas K).Space L) → Hermitian _ ((inducedJ (monodromyBundle L) c.H).J x))
    (reg : SourcePower.Regular c.H h)
    (power : ClosedPowerOn (SourcePower.fundamental c.H h) (sourceDim K.S.model L.Y.model - 1))
    [CompactSpace L.Y.carrier]

/-- Higgs morphisms of zero exterior degree for the two coupling forms. -/
abbrev Reduction.HiggsMaps :=
  {F : SmoothMorphism P Q // HiggsOfZeroWedgeDegree
    (Ω₁ := c.charts.coupling) (Ω₂ := d.charts.coupling)
    (g₁ := c.g) (g₂ := d.g) (θ := c.θ) (η := d.θ) (G := d.H)
    F h c.charts.conjugate d.charts.conjugate reg}

/-- Equivariant holomorphic maps on the monodromy fibers correspond to
Higgs morphisms of zero degree on the path quotients. -/
def Reduction.hodge :
    FlatMorphism L M ≃ c.HiggsMaps d h reg :=
  ((flatEquiv L M).trans (c.flatMaps d)).trans
    (UnifiedCharts.flatEquivAll h c.charts d.charts reg power)

theorem Reduction.hodge_apply
    (f : FlatMorphism L M) (p : PathCover K) (y : L.Y.carrier) :
    (c.hodge d h reg power f).val.map ((atlas K).point L p y) =
      (atlas K).point M p (f.ψ y) :=
  flatEquiv_apply L M f p y

theorem Reduction.hodge_onTotal
    (f : FlatMorphism L M) (x : L.Total) :
    (c.hodge d h reg power f).val.map ((atlas K).identity L x) =
      (atlas K).identity M (f.onTotal x) := rfl

/-- The geometric comparison in Theorem 1.13. -/
def Reduction.degreeEquiv :
    FlatMaps L M ≃ c.HiggsMaps d h reg :=
  (c.flatMaps d).trans (UnifiedCharts.flatEquivAll h c.charts d.charts reg power)

theorem Reduction.degreeEquiv_val
    (f : FlatMaps L M) : (c.degreeEquiv d h reg power f).val = f.val := rfl

theorem Reduction.degreeEquiv_symm_val
    (f : c.HiggsMaps d h reg) : ((c.degreeEquiv d h reg power).symm f).val = f.val := rfl

def Reduction.admissible :
    Admissible.Hom L M ↪ c.HiggsMaps d h reg :=
  (admissibleEmbedding L M).trans (c.degreeEquiv d h reg power).toEmbedding

theorem Reduction.admissible_apply
    (f : Admissible.Hom L M) (p : PathCover K) (y : L.Y.carrier) :
    (c.admissible d h reg power f).val.map ((atlas K).point L p y) =
      (atlas K).point M p (f.val.ψ y) :=
  flatEquiv_apply L M f.val p y

open ProjectiveMonodromy
variable {I J : Type} [Fintype I] [Fintype J]

/-- The admissible comparison when each projective orbit has a rational
chart. The inclusion is the one given by the original quotient maps. -/
def Reduction.projective
    (a : Coordinates L.Y I) (b : Coordinates M.Y J)
    (ha : RationalOrbits (L := L) a) (hb : RationalOrbits (L := M) b) :
    Admissible.Hom L M ≃ c.HiggsMaps d h reg :=
  (rationalFlatEquiv a b ha hb).trans (c.degreeEquiv d h reg power)

theorem Reduction.projective_eq_admissible
    (a : Coordinates L.Y I) (b : Coordinates M.Y J)
    (ha : RationalOrbits (L := L) a) (hb : RationalOrbits (L := M) b)
    (f : Admissible.Hom L M) :
    c.projective d h reg power a b ha hb f = c.admissible d h reg power f := rfl

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
