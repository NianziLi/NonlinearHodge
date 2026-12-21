import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion
import NonlinearBKNMorphism.Geometry.Correspondence.PathCover

/-!
# Development of the monodromy suspension

The suspension is the original quotient with its product atlas. In
a sheet the leaf through a point keeps its fiber coordinate constant.
The overlap formula identifies these germs for all representatives
of the same quotient point. Their derivatives give a horizontal lift
and realize the development used for the comparison of morphisms.
-/


noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open Filter Set
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u w v
local instance devRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance devRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}} {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]

namespace CoverAtlas
variable (D : CoverAtlas K B R S)


variable (L : ReductiveOfKahlerType K) [D.ContinuousDeck]


variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]

/-- The horizontal leaf germ in one sheet through (p,y). -/
def leaf (p : R) (y : L.Y.carrier) (s : S) := D.point L (D.branch p s) y

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier] in
theorem leaf_unique {p q : R} {y z : L.Y.carrier}
    (he : D.point L p y = D.point L q z) :
    D.leaf L p y =ᶠ[𝓝 (D.π p)] D.leaf L q z := by
  have hs : D.π p = D.π q := congrArg (D.project L) he
  have hq : D.π p ∈ D.sheet q := by rw [hs]; exact D.sheet_center q
  obtain ⟨γ,hγ⟩ := D.compare (D.sheet_center p) hq
  have h₀ : D.move γ p = q := by
    have h := hγ.eq_of_nhds
    rw [Function.comp_apply,show D.branch p (D.π p) = p from D.center p,hs] at h
    exact h.trans (D.center q)
  have hy : monodromy L γ y = z := D.point_injective L q
    ((by rw [← h₀]; exact D.point_orbit L γ p y : D.point L q (monodromy L γ y) =
      D.point L p y).trans he)
  filter_upwards [hγ] with s hs'
  rw [leaf,leaf,← hs',← hy,Function.comp_apply,D.point_orbit]

theorem leaf_smooth (p : R) (y : L.Y.carrier) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) ∞ (D.leaf L p y) (D.π p) :=
  (D.point_smooth L _).comp (D.π p) ((D.local_smooth p).prodMk (contMDiffAt_const (c := y)))

def path (x : D.Space L) := (D.onto L x).choose
def value (x : D.Space L) := (D.onto L x).choose_spec.choose


def horizontal (x : D.Space L) : B →ₗ[ℝ] B × L.Y.model :=
  (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model)
    (D.leaf L (D.path L x) (D.value L x)) (D.project L x)).toLinearMap

omit [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
theorem horizontal_point (p : R) (y : L.Y.carrier) (v : B) :
    D.horizontal L (D.point L p y) v =
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) (D.leaf L p y) (D.π p) v := by
  have he : D.point L p y = D.point L (D.path L (D.point L p y)) (D.value L (D.point L p y)) :=
    (D.onto L (D.point L p y)).choose_spec.choose_spec.symm
  exact DFunLike.congr_fun ((D.leaf_unique L he).mfderiv_eq
    (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B × L.Y.model))).symm v

theorem split (x : D.Space L) (v : B) :
    mfderiv 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B) (D.project L) x (D.horizontal L x v) = v := by
  obtain ⟨p,y,rfl⟩ := D.onto L x
  have hh : D.project L ∘ D.leaf L p y =ᶠ[𝓝 (D.π p)] id := D.right p
  have he := hh.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hm := (D.leaf_smooth L p y).mdifferentiableAt (by simp)
  have hp := (D.project_smooth L (D.leaf L p y (D.π p))).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hp hm,mfderiv_id] at he
  have hl : D.leaf L p y (D.π p) = D.point L p y :=
    congrArg (fun q => D.point L q y) (D.center p)
  rw [D.horizontal_point]
  rw [hl] at he
  exact DFunLike.congr_fun he v

theorem parallel (p : R) (y : L.Y.carrier) (v : B) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) (fun q => D.point L q y) p v =
      D.horizontal L (D.point L p y) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v) := by
  have h : (fun q => D.point L q y) =ᶠ[𝓝 p] D.leaf L p y ∘ D.π :=
    (D.point_near L p).mono fun _ h => h y
  have he := h.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B × L.Y.model))
  have hp : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p :=
    (D.smooth p).mdifferentiableAt (by simp)
  rw [he, mfderiv_comp _ ((D.leaf_smooth L p y).mdifferentiableAt (by simp)) hp]
  exact (D.horizontal_point L p y (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v)).symm


variable [T2Space S] [SecondCountableTopology S] [Nonempty L.Y.carrier]

omit [D.ContinuousDeck] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier] [T2Space S] [SecondCountableTopology S] in
theorem project_surjective (hs : Function.Surjective D.π) : Function.Surjective (D.project L) := by
  intro s
  obtain ⟨p,rfl⟩ := hs s
  exact ⟨D.point L p (Classical.arbitrary _),rfl⟩

/-- The complex fiber bundle with the original orbit classes as total space. -/
def bundle (hs : Function.Surjective D.π) :
    ComplexFiberBundleOver B L.Y.model (D.Space L) S L.Y.carrier :=
  HolomorphicSubmersion.bundle (D.project L) (D.project_hol L)
    (D.project_surjective L hs) (D.project_smooth L) (by
      intro s
      obtain ⟨p,rfl⟩ := hs s
      exact ⟨D.sheet p,D.chart L p,D.sheet_center p,D.trivialization L p⟩)

def connection (hs : Function.Surjective D.π) : Horizontal (D.bundle L hs) where
  lift := D.horizontal L
  base := D.split L

/-- Every nonempty monodromy fiber yields the product development used
in the flat morphism equivalence. -/
def development (hs : Function.Surjective D.π) :
    Development D L (D.connection L hs) where
  e := D.identity L
  over _ _ := rfl
  smooth := D.point_smooth L
  read := D.coord L
  inverse := D.inverse_near L
  regular p y := D.coordinate_smooth L p (x := D.point L p y) (D.sheet_center p)
  parallel := D.parallel L
  complex p y v w he := by
    have h := (complex_iff y ((D.point_smooth L (p,y)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id) |>.mdifferentiableAt (by simp))).mp
      (D.point_hol L p y) v
    change mfderiv 𝓘(ℝ,L.Y.model) 𝓘(ℝ,B × L.Y.model) (D.point L p) y v = w.val at he
    exact h.trans (congrArg (fun z : B × L.Y.model => Complex.I • z) he)

end CoverAtlas


namespace PathCover

variable (K : KahlerBase.{u}) (L : ReductiveOfKahlerType K)

instance continuousDeck : (atlas K).ContinuousDeck := ⟨deck_continuous K⟩

local instance underlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

/-- The entire development for a monodromy object, using the canonical
cover of path classes. -/
def development [Nonempty L.Y.carrier] :
    Development (atlas K) L ((atlas K).connection L (surjective K)) :=
  (atlas K).development L (surjective K)

end PathCover
end NonlinearBKNMorphism.Graphs.Suspension

