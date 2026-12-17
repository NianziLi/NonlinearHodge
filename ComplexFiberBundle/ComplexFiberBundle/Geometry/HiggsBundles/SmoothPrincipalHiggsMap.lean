import ComplexFiberBundle.Geometry.HiggsBundles.SmoothHiggsMap
import ComplexFiberBundle.Algebra.LieGroups.HolomorphicActionCharts

/-! # Higgs maps from common smooth principal frames -/

noncomputable section

open Complex Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.HiggsMorphisms

open AssociatedHiggs

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local instance smoothPrincipalRealModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model
local instance smoothPrincipalTowerModel (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {S X Y U V H : ComplexManifold.{u}}

/-- A holomorphic fiber map written in centered coordinates. -/
def inFiberCoordinates (ψ : ComplexManifold.HolomorphicMap U V) (y : U.carrier) :
    U.model → V.model :=
  encode V (ψ y) ∘ ψ ∘ decode U y

theorem inFiberCoordinates_hasFDerivAt
    (ψ : ComplexManifold.HolomorphicMap U V) (y : U.carrier) :
    HasFDerivAt (inFiberCoordinates ψ y) (mfderiv J(U) J(V) ψ y) 0 := by
  have h₁ : HasMFDerivAt J(U) J(V) ψ (decode U y 0) (mfderiv J(U) J(V) ψ y) := by
    rw [decode_zero]
    exact (ψ.holomorphic y).hasMFDerivAt
  have h₂ : HasMFDerivAt J(U) J(V) (ψ ∘ decode U y) 0 (mfderiv J(U) J(V) ψ y) := by
    simpa only [ContinuousLinearMap.comp_id] using! h₁.comp 0 (decode_derivative_zero U y)
  have h₃ : HasMFDerivAt J(V) J(V) (encode V (ψ y)) ((ψ ∘ decode U y) 0)
      (ContinuousLinearMap.id ℂ V.model) := by
    change HasMFDerivAt J(V) J(V) (encode V (ψ y)) (ψ (decode U y 0)) (ContinuousLinearMap.id ℂ V.model)
    rw [decode_zero]
    exact encode_derivative_center V (ψ y)
  exact ((h₃.comp 0 h₂).hasFDerivAt).congr_fderiv (ContinuousLinearMap.id_comp _)

/-- Product-chart data at an actual bundle point. Both vertical fields
come from a common principal coefficient before differentiating the
fiber actions. -/
structure SmoothPrincipalMapAt {A B : Object S} (F : A.total.carrier → B.total.carrier)
    (x : A.total.carrier) (ψ : ComplexManifold.HolomorphicMap U V) where
  fiberPoint : U.carrier
  chart : SmoothProductMapAt S F x U.model V.model
  centered : (chart.sourceChart (extChartAt J(A.total) x x)).2 = 0
  fiber_chart : chart.fiber = inFiberCoordinates ψ fiberPoint
  origin : H.carrier
  orbit₁ : H.carrier → U.carrier
  orbit₂ : H.carrier → V.carrier
  orbit_center : orbit₁ origin = fiberPoint
  equivariant : ψ ∘ orbit₁ = orbit₂
  orbit_hol : MDifferentiableAt J(H) J(U) orbit₁ origin
  principalDbar : S.model → H.model
  principalHiggs : S.model → H.model
  sourceDbar (b : S.model) :
    chart.sourceCoeff b = mfderiv J(H) J(U) orbit₁ origin (principalDbar b)
  targetDbar (b : S.model) :
    chart.targetCoeff b = mfderiv J(H) J(V) orbit₂ origin (principalDbar b)
  sourceTheta (b : S.model) :
    A.theta x b = chart.sourceDerivative (0,mfderiv J(H) J(U) orbit₁ origin (principalHiggs b))
  targetTheta (b : S.model) :
    B.theta (F x) b = chart.targetDerivative (0,mfderiv J(H) J(V) orbit₂ origin (principalHiggs b))

variable {A B : Object S} {F : A.total.carrier → B.total.carrier}
  {x : A.total.carrier} {ψ : ComplexManifold.HolomorphicMap U V}
  (P : SmoothPrincipalMapAt (H := H) F x ψ)

private theorem SmoothPrincipalMapAt.fiber_deriv_eq :
    P.chart.fiberDerivative = (show U.model →L[ℂ] V.model from mfderiv J(U) J(V) ψ P.fiberPoint) := by
  have h := P.chart.fiber_differentiates
  rw [P.fiber_chart, P.centered] at h
  exact h.unique (inFiberCoordinates_hasFDerivAt ψ P.fiberPoint)

theorem SmoothPrincipalMapAt.orbit_deriv (b : H.model) :
    P.chart.fiberDerivative (mfderiv J(H) J(U) P.orbit₁ P.origin b) =
      mfderiv J(H) J(V) P.orbit₂ P.origin b := by
  rw [P.fiber_deriv_eq]
  have h := differential_equivariance P.orbit₁ P.orbit₂ ψ P.equivariant P.origin P.orbit_hol b
  rw [P.orbit_center] at h
  exact h

include P in
/-- The associated comparison is holomorphic for the two induced
Dolbeault operators, even though the principal frames are smooth. -/
theorem SmoothPrincipalMapAt.holomorphicAt : MDifferentiableAt J(A.total) J(B.total) F x :=
  P.chart.holomorphicAt (fun b => by
    rw [P.sourceDbar b, P.targetDbar b]
    exact P.orbit_deriv (P.principalDbar b))

include P in
theorem SmoothPrincipalMapAt.intertwines (b : S.model) :
    mfderiv J(A.total) J(B.total) F x (A.theta x b) = B.theta (F x) b := by
  rw [P.sourceTheta b,P.targetTheta b]
  erw [P.chart.deriv_vertical P.holomorphicAt, P.orbit_deriv]

end NonlinearHodge.PaperGeometry.HiggsMorphisms
