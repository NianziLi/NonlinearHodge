import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveHiggs

/-!
# The sign convention of the projective infinitesimal action

The vector atlas defines τ by the curve with velocity −Mv. Apply the
positive matrix action to the negative form, for both the Higgs field
and its adjoint.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance projectiveTauBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveTauRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance projectiveTauT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance projectiveTauSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

open Graphs.ComplexCoordinates Graphs Sections NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open scoped ComplexConjugate

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "Mat" => E →L[ℂ] E
set_option maxHeartbeats 1400000


variable (T : Higgs D.frames)

def oppositeHiggs : Higgs D.frames where
  form i s := -(T.form i s)
  type10 i s hs v := by
    change -(T.form i s (Complex.I • v)) = Complex.I • (-(T.form i s v))
    rw [T.type10 i s hs,smul_neg]
  smooth i s hs := (T.smooth i s hs).neg
  gauge i j s hi hj v := by
    ext w
    change -(T.form j s v (D.frames.coordChange i j s w)) =
      D.frames.coordChange i j s (-(T.form i s v w))
    rw [map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun (T.gauge i j s hi hj v) w)

def tauHiggs :=
  D.projectiveHiggs (D.oppositeHiggs T)

def tauConjugate :=
  D.projectiveConjugate (D.oppositeHiggs T)

theorem tauConjugate_smooth :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    SmoothConjugateField D.bundle (D.tauConjugate T) :=
  D.projectiveConjugate_smooth (D.oppositeHiggs T)

theorem affine_tau_acts :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.affine.acts (fun s b => -(T.action s b)) (D.tauHiggs T) (D.tauConjugate T) :=
  D.affine_acts (D.oppositeHiggs T)

theorem tauHiggs_val (x : D.Space) (b : B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    realVertical D.bundle x ((D.tauHiggs T).field x b) =
      D.projectiveVector x (-(T.action (D.proj x) b)) := rfl

theorem tauConjugate_val (x : D.Space) (b : B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    realVertical D.bundle x (D.tauConjugate T x (baseBar b)) =
      D.projectiveVector x (-(T.action (D.proj x) b).adjoint) := by
  let _ := ProjectiveModel.charts D.rank
  let _ := ProjectiveModel.manifold D.rank
  change D.projectiveVector x (-(T.action (D.proj x) b)).adjoint = _
  rw [map_neg]

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
