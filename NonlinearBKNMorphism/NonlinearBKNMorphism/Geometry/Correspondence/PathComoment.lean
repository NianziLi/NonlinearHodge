import NonlinearBKNMorphism.Geometry.Correspondence.PathFiberFrame
import NonlinearBKNMorphism.Geometry.Correspondence.FrameComoment
import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionHarmonic

/-!
# The normalized comoment on a monodromy suspension

In a reduced frame the comoment domain is the space of fundamental
fields, with no effectivity assumption. This description holds in
every reduced frame and computes the vertical differential of the
comoment on any smooth family.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

@[instance_reducible] private def momentQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance pathComomentAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  momentQuotient _

set_option maxHeartbeats 1200000

namespace FrameAt
variable {L form H} {s : K.S.carrier} (fr : FrameAt L form H s)
    [Nonempty L.Y.carrier]

def verticalFrame : FiberFrameAt B V Y V (bundleP).f s where
  eval := fr.equiv
  push y := (verticalSpace B V (bundleP).f (fr.eval y)).subtype.comp (fr.deriv y).toLinearMap
  injective y := Subtype.val_injective.comp (fr.deriv y).injective
  vertical y v := (fr.deriv y v).property

theorem change_frame (fr' : FrameAt L form H s)
    (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p) :
    fr.verticalFrame.Change fr'.verticalFrame K₀ := by
  obtain ⟨k,h,h'⟩ := fr.change fr' eqv
  exact ⟨k,fun y => Subtype.ext (h y),h'⟩

end FrameAt

variable [Nonempty L.Y.carrier]

def chosen (s : S) := Classical.choice (FrameAt.exists_of_base L form H s)

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

open Global

def moment : FiberComoment B V (bundleP).f :=
  frameComoment R.action R.associated.o (fun s => (chosen L form H s).verticalFrame)

variable (h : SuspendedMetric.Kahler L.Y form)

omit [Nonempty L.Y.carrier] [IsTopologicalGroup (stabilizer L form)]
    [CompactSpace (stabilizer L form)] [MeasurableSpace (stabilizer L form)]
    [BorelSpace (stabilizer L form)] [ContinuousSMul (stabilizer L form) L.Y.carrier]
    [FiniteDimensional ℝ Z] in
include h in
theorem nondegenerate (y : Y) (v : V) (hv : ∀ w, R.action.form y v w = 0) : v = 0 := by
  by_contra h₀
  have hp : 0 < R.action.form y v (Complex.I • v) := by
    rw [R.model,h.smul]
    simpa using h.positive y v h₀
  exact hp.ne (hv _).symm

variable {s : K.S.carrier} (fr : FrameAt L form H s)
    (W : (x : CoverAtlas.Space (atlas K) L) → TangentSpace 𝓘(ℝ,K.S.model × L.Y.model) x)

include h

theorem along_iff :
    FiberComoment.along (bundleP).f W s ∈ R.moment.space s ↔
      ∃ a : Z, ∀ y, (W (fr.eval y) : A) =
        ((fr.deriv y (fundamental K₀ Z V y a)).val : A) :=
  FiberFrameAt.mem_iff (M := R.action) (Z := W) (e := fun t => (chosen L form H t).verticalFrame)
    (w := fr.verticalFrame) (s := s)
    R.associated.act R.preserves (R.nondegenerate h) R.associated.o
    ((chosen L form H s).change_frame fr eqv) (fr.change_frame (chosen L form H s) eqv)

theorem moment_value {a : Z}
    (ha : ∀ y, (W (fr.eval y) : A) = ((fr.deriv y (fundamental K₀ Z V y a)).val : A))
    (y : Y) :
    R.moment.value W (fr.eval y) =
      (R.action.normalized R.associated.o).μ y a :=
  FiberFrameAt.value_eq (M := R.action) (Z := W) (e := fun t => (chosen L form H t).verticalFrame)
    (w := fr.verticalFrame) (s := s)
    R.associated.act R.preserves (R.nondegenerate h) R.associated.o
    ((chosen L form H s).change_frame fr eqv) (a := a) ha y

theorem moment_vertical (c : Chart.Cover R.associated) {a : Z}
    (ha : ∀ y, (W (fr.eval y) : A) = ((fr.deriv y (fundamental K₀ Z V y a)).val : A))
    (y : Y) (hs : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) (R.moment.value W) (fr.eval y))
    (v : verticalSpace B V (bundleP).f (fr.eval y)) :
    D A ℝ (R.moment.value W) (fr.eval y) v.val =
      -(R.metric h c).omegaRel.form (fr.eval y) (fr.deriv y (fundamental K₀ Z V y a)) v := by
  obtain ⟨w,rfl⟩ := (fr.deriv y).surjective v
  have he : R.moment.value W ∘ fr.eval =
      fun z => (R.action.normalized R.associated.o).μ z a :=
    funext (R.moment_value h fr W ha)
  have hg := mfderiv_comp y (f := fr.eval) hs
    ((fr.smooth y).mdifferentiableAt (by simp))
  rw [he] at hg
  rw [fr.metric eqv R h c,← R.model,fr.deriv_val]
  exact (DFunLike.congr_fun hg.symm w).trans
    ((R.action.normalized R.associated.o).moment y a w)

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
