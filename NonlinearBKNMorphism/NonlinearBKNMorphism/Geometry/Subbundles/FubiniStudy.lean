import NonlinearBKNMorphism.Geometry.Subbundles.AffineRestriction
import NonlinearBKNMorphism.Geometry.Subbundles.DualRegular
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveFamily

/-!
# The vertical Fubini–Study metric on an actual projective bundle

Its form is the vertical restriction of the normalized curvature of
the hyperplane line. This restriction is independent of the connection
used to compute the curvature.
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

local instance fsBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance fsRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fsT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance fsSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


local notation "X₀" => B × Model m
local notation "δ" => Coupling.Global.D

set_option maxHeartbeats 650000


open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Sections Graphs.Hamiltonian

private theorem affine_coord (x : D.Space) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.affine.coord (D.proj x) x =
      D.coordinate (D.frames.indexAt (D.proj x)) (D.preferred x) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  have he : D.affine.frame (D.proj x) x = D.preferred x := by
    change (chart_cover D.rank (D.product (D.frames.indexAt (D.proj x)) x).2).choose =
      (chart_cover D.rank (D.ray x)).choose
    rw [D.prod_center]
  rw [AffineLines.coord,he]
  rfl

theorem affine_derivative (x : D.Space) (v : X₀) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    δ X₀ (Model m) (D.affine.coord (D.proj x) x) x v = v.2 := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  rw [D.affine_coord x]
  exact D.coord_preferred x v

variable (L : D.frames.Connection)

theorem dual_vertical_positive (x : D.Space) (v : verticalSpace B (Model m) D.proj x)
    (hv : v ≠ 0) :
    0 < val (D.dualForm L) x ![v.val,(D.verticalJ x v).val] := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  refine D.affine.dual_positive L.diff x v ?_
  intro h
  have he : (show X₀ from v.val).2 = 0 := (D.affine_derivative x v.val).symm.trans h
  exact hv (Subtype.ext (Prod.ext ((D.base_deriv x v.val).symm.trans v.property) he))

/-- The normalized Fubini–Study metric on the projectivization of a Hermitian bundle. -/
def fubiniStudy :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    FiberwiseKahlerMetric D.bundle := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  exact RestrictedMetric.fiberMetric D.bundle (D.dualForm L) (D.dual_smooth L)
    (D.dual_closed L) (D.affine.dual_invariant L.diff) (D.dual_vertical_positive L)

theorem fubiniStudy_apply (x : D.Space) (u v : verticalSpace B (Model m) D.proj x) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    (D.fubiniStudy L).omegaRel.form x u v = val (D.dualForm L) x ![u.val,v.val] := rfl

theorem fubiniStudy_eq :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.affine.FubiniStudy (D.fubiniStudy L) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact D.affine.dual_vertical L.diff

theorem fubiniStudy_unique :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ (g : FiberwiseKahlerMetric D.bundle), D.affine.FubiniStudy g → g = D.fubiniStudy L := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro g hg
  have he : g.omegaRel.form = (D.fubiniStudy L).omegaRel.form := by
    funext x
    ext u v
    exact (hg x u v).trans (D.fubiniStudy_eq L x u v).symm
  cases g with
  | mk w p =>
    generalize D.fubiniStudy L = g' at *
    cases g' with
    | mk w' p' =>
      cases w
      cases w'
      cases he
      rfl

theorem fubiniStudy_independent (L' : D.frames.Connection) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.fubiniStudy L' = D.fubiniStudy L := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact D.fubiniStudy_unique L _ (D.fubiniStudy_eq L')

theorem dual_vertical_independent (L' : D.frames.Connection)
    (x : D.Space) (u v : verticalSpace B (Model m) D.proj x) :
    val (D.dualForm L') x ![u.val,v.val] = val (D.dualForm L) x ![u.val,v.val] := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  rw [← D.fubiniStudy_apply L' x u v, ← D.fubiniStudy_apply L x u v,
    D.fubiniStudy_independent L L']

theorem fubiniStudy_induces (hl : L.Metric) {R : RealConnection B (Model m) D.proj} :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.affine.Parallel L.gaugeAt R →
      Bochner.Induces (D.fubiniStudy L) R (fun x => bilinear (val (D.dualForm L) x)) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact D.affine.induces L.diff (unitary_gaugeAt L hl) (D.fubiniStudy_eq L)

theorem fubiniStudy_preserves (hl : L.Metric) {R : RealConnection B (Model m) D.proj} :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.affine.Parallel L.gaugeAt R → PreservesFiberForm (D.fubiniStudy L) R := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro hR
  exact RestrictedMetric.preserves_of_closed D.bundle (D.dualForm L)
    (D.dual_smooth L) (D.dual_closed L) (D.fubiniStudy_induces L hl hR)

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

