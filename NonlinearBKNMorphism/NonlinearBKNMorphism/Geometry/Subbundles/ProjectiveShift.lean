import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveTau
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveParallel

/-!
# Projectivization of the shifted connection

The form L + T + T* is a connection in the original vector atlas.
Its horizontal lift to the space of lines agrees with the nonlinear
total connection formed using the infinitesimal action τ.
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

local instance projectiveShiftBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveShiftRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance projectiveShiftT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance projectiveShiftSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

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


open private realAdjoint from NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveField

variable (L : Connection D.frames) (T : Higgs D.frames)

private def fullForm (i : ι) (s : S) : B →L[ℝ] Mat :=
  L.form i s + T.form i s + realAdjoint.comp (T.form i s)

/-- The shifted connection on the original vector bundle. -/
def shiftedConnection : Connection D.frames where
  form := D.fullForm L T
  smooth i s hs := by
    have h := T.smooth i s hs
    have e := (contDiffAt_const (c := realAdjoint (E := E))).clm_comp h
    exact ((L.smooth i s hs).add h).add e
  gauge i j s hi hj v := by
    let c := chartAt B s
    have hx : s ∈ c.source := mem_chart_source _ _
    have he : c.symm (c s) ∈ D.frames.baseSet i ∩ D.frames.baseSet j := by
      rw [c.left_inv hx]
      exact ⟨hi,hj⟩
    filter_upwards [L.gauge i j s hi hj v,T.gauge_part hi hj v,
      (c.symm.continuousAt (c.map_source hx)).eventually
        (((D.frames.isOpen_baseSet i).inter (D.frames.isOpen_baseSet j)).eventually_mem he)]
      with z h₁ h₂ hz
    have h₃ : (T.part j s v z).adjoint.comp (D.frames.transition i j s z) =
        (D.frames.transition i j s z).comp (T.part i s v z).adjoint :=
      D.adjoint_gauge T hz.1 hz.2 (fderiv ℝ (chartAt B (c.symm z) ∘ c.symm) z v)
    let g := D.frames.transition i j s z
    let dg := fderiv ℝ (D.frames.transition i j s) z v
    change (inBase L.form j s z v + T.part j s v z + (T.part j s v z).adjoint).comp g =
      g.comp (inBase L.form i s z v + T.part i s v z + (T.part i s v z).adjoint) - dg
    unfold g dg
    rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_add,h₁,h₂,h₃]
    abel

omit [FiniteDimensional ℂ B] [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem shiftedConnection_form (i : ι) (s : S) (b : B) :
    (D.shiftedConnection L T).form i s b = L.form i s b + T.form i s b +
      (T.form i s b).adjoint := rfl

theorem projective_shift :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    totalConnection D.bundle (D.hLift L) (D.tauHiggs T) (D.tauConjugate T)
      (D.tauConjugate_smooth T) = D.hLift (D.shiftedConnection L T) := by
  let _ := ProjectiveModel.charts D.rank
  let _ := ProjectiveModel.manifold D.rank
  have eq_conn {U W : RealConnection B W₀ D.proj}
      (h : ∀ t b, U.lift t b = W.lift t b) : U = W := by
    have e : U.lift = W.lift := funext fun t => LinearMap.ext (h t)
    cases U
    cases W
    cases e
    rfl
  apply eq_conn
  intro t b
  let s := D.proj t
  let i := D.frameIndex t
  let w := D.lineFrame t t
  let d := fderiv ℝ (ratioCoord (D.preferred t)) w
  let M := T.form i s b
  let A := L.form i s b
  change (b,d (-(A w))) +
    (((0 : B),d ((-M) w)) + ((0 : B),d ((-M).adjoint w))) =
    (b,d (-((A + M + M.adjoint) w)))
  rw [map_neg]
  apply Prod.ext
  · simp
  · simp only [Prod.snd_add,add_apply,neg_apply,map_neg,map_add]
    abel

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
