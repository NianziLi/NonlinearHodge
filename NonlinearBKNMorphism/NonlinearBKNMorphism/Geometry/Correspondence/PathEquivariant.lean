import NonlinearBKNMorphism.Geometry.Correspondence.PathComoment
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersionLie
import NonlinearBKNMorphism.Geometry.Correspondence.FieldDomain

/-!
# Equivariance of the normalized comoment on the path suspension

Restrict two admissible fields to one fiber and express both in the
same reduced frame. Naturality transports the Lie bracket through the
frame. The resulting commutator represents the bracket in the domain
of the normalized comoment, even for a noneffective action.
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

local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)

@[instance_reducible] private def eqvQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance pathEquivariantAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  eqvQuotient _

set_option maxHeartbeats 1200000

open Global Hamiltonian VectorField Filter

variable [Nonempty L.Y.carrier]

private theorem exists_frame_at_point (x : X) :
    ∃ s : S, ∃ fr : FrameAt L form H s, ∃ y : Y, fr.eval y = x := by
  let fr := chosen L form H ((bundleP).f x)
  obtain ⟨y,hy⟩ := fr.equiv.surjective ⟨x,rfl⟩
  exact ⟨_,fr,y,congrArg Subtype.val hy⟩

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]
    (R : ReductionData L form H eqv (Z := Z))

local notation "IX" => 𝓘(ℝ,A)

theorem frame_bracket {r s : S} (fr : FrameAt L form H s) (hs : s ∈ (chartAt B r).source)
    {U W : (x : X) → TangentSpace IX x}
    (hU : R.moment.Admissible U r) (hW : R.moment.Admissible W r)
    {a b : Z}
    (ha : ∀ y, (U (fr.eval y) : A) = (fr.deriv y (fundamental K₀ Z V y a)).val)
    (hb : ∀ y, (W (fr.eval y) : A) = (fr.deriv y (fundamental K₀ Z V y b)).val)
    (y : Y) :
    (mlieBracket IX U W (fr.eval y) : A) =
      (fr.deriv y (fundamental K₀ Z V y (commutator K₀ a b))).val := by
  have hy : (bundleP).f (fr.eval y) ∈ (chartAt B r).source := by
    rw [show (bundleP).f (fr.eval y) = s from fr.projects y]
    exact hs
  have ht := mlieBracket_related (f := fr.eval) (x := y)
    («V» := fun t => fundamental K₀ Z V t a) (W := fun t => fundamental K₀ Z V t b)
    (V' := U) (W' := W) (fr.smooth y)
    ((smooth_fundamental (K := K₀) («Y» := Y) (E := V) a y).mdifferentiableAt (by simp))
    ((smooth_fundamental (K := K₀) («Y» := Y) (E := V) b y).mdifferentiableAt (by simp))
    ((hU _ hy).1.mdifferentiableAt (by simp)) ((hW _ hy).1.mdifferentiableAt (by simp))
    (Eventually.of_forall fun t => ((ha t).trans (fr.deriv_val t _)).symm)
    (Eventually.of_forall fun t => ((hb t).trans (fr.deriv_val t _)).symm)
  rw [mlieBracket_fundamental] at ht
  exact ht.symm.trans (fr.deriv_val _ _).symm

/-- Both closure of the comoment domain and the equivariance formula
follow from the smooth stabilizer action in the reduced frames. -/
theorem equivariant (h : SuspendedMetric.Kahler L.Y form) (c : Chart.Cover R.associated) :
    GeometricData.Equivariant (P := bundleP) (R.metric h c) R.moment := by
  intro r U hU W hW x hx
  obtain ⟨s,fr,y,rfl⟩ := exists_frame_at_point L form H x
  have hp : (bundleP).f (fr.eval y) = s := fr.projects y
  have hs : s ∈ (chartAt B r).source := hp ▸ hx
  have hu := (hU (fr.eval y) hx).2
  have hw := (hW (fr.eval y) hx).2
  rw [hp] at hu hw
  obtain ⟨a,ha⟩ := (R.along_iff h fr U).mp hu
  obtain ⟨b,hb⟩ := (R.along_iff h fr W).mp hw
  have hd := R.frame_bracket fr hs hU hW ha hb
  have hm : FiberComoment.along (bundleP).f (mlieBracket IX U W) ((bundleP).f (fr.eval y)) ∈
      R.moment.space ((bundleP).f (fr.eval y)) := by
    rw [hp]
    exact (R.along_iff h fr _).mpr ⟨commutator K₀ a b,hd⟩
  refine ⟨hm,?_⟩
  have h₁ : fiberValue (P := bundleP) R.moment U (fr.eval y) (hU _ hx).2 =
      fr.deriv y (fundamental K₀ Z V y a) := Subtype.ext (ha y)
  have h₂ : fiberValue (P := bundleP) R.moment W (fr.eval y) (hW _ hx).2 =
      fr.deriv y (fundamental K₀ Z V y b) := Subtype.ext (hb y)
  rw [← R.moment.value_eq _ hm, R.moment_value h fr _ hd, h₁, h₂,
    fr.metric eqv R h c, ← R.model]
  exact (R.action.normalized R.associated.o).bracket y a b
    ((smooth_inverse_orbit (K := K₀) (L := Z) (E := V) y).mdifferentiable (by simp) 1)
    ((smooth_adjoint_apply (K := K₀) b).mdifferentiable (by simp) 1)

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
