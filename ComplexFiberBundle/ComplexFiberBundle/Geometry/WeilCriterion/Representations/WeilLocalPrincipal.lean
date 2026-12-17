import ComplexFiberBundle.Analysis.ODE.PrincipalEquationHolomorphy
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilPrincipalMonodromy

/-! # The numerical splitting criterion from local principal data -/

noncomputable section

open TopologicalSpace ContinuousMonoidHom
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open CoverDolbeault AdaptedFrames FlatCharts

variable {GroupModel : ComplexManifold} [Group GroupModel.carrier]
  {X E V ι κ P W A L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [Module (MonoidAlgebra ℂ GroupModel.carrier) P] [Module (MonoidAlgebra ℂ GroupModel.carrier) W]
  [IsScalarTower ℂ (MonoidAlgebra ℂ GroupModel.carrier) P] [IsScalarTower ℂ (MonoidAlgebra ℂ GroupModel.carrier) W]
  [TopologicalSpace X] [ChartedSpace E X]
  {B Total Transverse : ComplexManifold}
  [ChartedSpace ℂ B.carrier] [LocallyPathConnectedSpace B.carrier]
  {f : X → B.carrier} {U : OpenCover X ι} {k : Atlas (E := E) (B := ℂ) f U V}
  {O : κ → Opens B.carrier} {g : κ → κ → B.carrier → GroupModel.carrier}
  {baseChange : κ → κ → B.carrier → ℂ →L[ℂ] ℂ} {shift : κ → κ → B.carrier → ℂ → P}
  [CommGroup A] [Group L] [TopologicalSpace (A × L)] [IsTopologicalGroup (A × L)]
  [SimplyConnectedSpace (A × L)] [LocallyPathConnectedSpace GroupModel.carrier]
  (p : A × L →* GroupModel.carrier) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (c : FundamentalGroup GroupModel.carrier (1 : GroupModel.carrier))
  {I M : Type*} (degree : M → ℤ) (character : M → GroupModel.carrier →ₜ* ℂˣ)
  (remakDegree : I → ℤ) (adj : Prop) (τ : P →ₗ[MonoidAlgebra ℂ GroupModel.carrier] W)
  (C : ActionCharts k O g baseChange (fun i j s v => τ (shift i j s v)))

local notation "Principal" => ConnectionForms O g baseChange shift

/-- The Weil criterion applied to differential splittings on the original
principal bundle. The first integrals are local Frobenius data. Completeness
and the principal parallel transport are constructed from them. -/
theorem flatSplitting_iff_weil_localPrincipal [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ GroupModel.carrier) W]
    [Finite (p.comp (MonoidHom.inr A L)).ker]
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (genus : ℕ) {s : B.carrier}
    (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus)
    (hτ : Function.Injective τ) (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = characterWindingHom p cover onto (character χ) (Additive.ofMul c))
    (bundle : PrincipalGeometry Total B GroupModel)
    (lift : Principal → ∀ x : Total.carrier, TangentSequence.HorizontalLift
      (E := Total.model) (B := B.model) bundle.projection.toFun x)
    (invariant : ∀ a, bundle.Invariant (lift a))
    (first : ∀ (a : Principal), (∀ i x u v, principalCurvature a br i x u v = 0) →
      ∀ x, FirstIntegral (lift a) Transverse x)
    (compareClass : ∀ (a : Principal) (h : ∀ i x u v, principalCurvature a br i x u v = 0),
      let Y := bundle.completePrincipalOfFirstIntegrals (first a h) (invariant a)
      c = principalSurfaceClass p cover onto Y.1 Y.2 presentation) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c :=
  flatSplitting_iff_weil_principalTransport p cover onto c degree character remakDegree adj τ C
    inverseHol D genus presentation hτ br alt weil azadBiswas ramanathan
    (fun a h => bundle.completePrincipalOfFirstIntegrals (first a h) (invariant a)) compareClass

/-- Corollaries 1.5 and 3.24 using the splitting constructed from the affine
connection forms on the original principal bundle. The first integrals and
comparison of the characteristic class remain explicit. -/
theorem flatSplitting_iff_weil_principalForms [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ GroupModel.carrier) W]
    [Finite (p.comp (MonoidHom.inr A L)).ker]
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (genus : ℕ) {s : B.carrier}
    (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus)
    (hτ : Function.Injective τ) (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = characterWindingHom p cover onto (character χ) (Additive.ofMul c))
    (bundle : PrincipalGeometry Total B GroupModel)
    (frames : bundle.FormCoordinates O g baseChange shift)
    (first : ∀ (a : Principal), (∀ i x u v, principalCurvature a br i x u v = 0) →
      ∀ x, FirstIntegral (bundle.tangentLiftOfForms frames a) Transverse x)
    (compareClass : ∀ (a : Principal) (h : ∀ i x u v, principalCurvature a br i x u v = 0),
      let Y := bundle.completePrincipalOfFirstIntegrals (first a h) (bundle.tangentLiftOfForms_invariant frames a)
      c = principalSurfaceClass p cover onto Y.1 Y.2 presentation) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c :=
  flatSplitting_iff_weil_localPrincipal p cover onto c degree character remakDegree adj τ C
    inverseHol D genus presentation hτ br alt weil azadBiswas ramanathan bundle
    (bundle.tangentLiftOfForms frames) (bundle.tangentLiftOfForms_invariant frames) first compareClass


/-- The principal connection in the Weil criterion can be integrated by
solving one ordinary complex ODE in the group coordinates at each base point.
Local holomorphy of the right-hand sides is the analytic input to the construction. -/
theorem flatSplitting_iff_weil_complexODE [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ GroupModel.carrier) W]
    [Finite (p.comp (MonoidHom.inr A L)).ker]
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (genus : ℕ) {s : B.carrier}
    (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus)
    (hτ : Function.Injective τ) (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = characterWindingHom p cover onto (character χ) (Additive.ofMul c))
    (bundle : PrincipalGeometry Total B GroupModel)
    (frames : bundle.FormCoordinates O g baseChange shift)
    (equations : ∀ (a : Principal) (b : B.carrier),
      PrincipalGeometry.ComplexEquationCharts bundle (bundle.coefficientsOfForms frames a) b)
    (compareClass : ∀ (a : Principal),
      let Y := bundle.completePrincipalOfComplexEquations (bundle.coefficientsOfForms frames a) (equations a)
      c = principalSurfaceClass p cover onto Y.1 Y.2 presentation) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c :=
  flatSplitting_iff_weil_principalTransport p cover onto c degree character remakDegree adj τ C
    inverseHol D genus presentation hτ br alt weil azadBiswas ramanathan
    (fun a _ => bundle.completePrincipalOfComplexEquations (bundle.coefficientsOfForms frames a) (equations a))
    (fun a _ => compareClass a)

/-- The Weil criterion from the given holomorphic principal connection
forms in compatible base charts. The equation, its holomorphicity, its
local solutions and the monodromy are derived from these forms. -/
theorem flatSplitting_iff_weil_baseFormCharts [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsSemisimpleModule (MonoidAlgebra ℂ GroupModel.carrier) W]
    [Finite (p.comp (MonoidHom.inr A L)).ker]
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, ℂ × V) 𝓘(ℂ,E)
      (k.chart i).symm (k.chart i x.val))
    (D : C.FiberFields) (genus : ℕ) {s : B.carrier}
    (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus)
    (hτ : Function.Injective τ) (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alt : ∀ w, br w w = 0)
    (weil : adj ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adj ∧ ∀ χ, degree χ = 0)
    (ramanathan : ∀ χ, degree χ = characterWindingHom p cover onto (character χ) (Additive.ofMul c))
    (bundle : PrincipalGeometry Total B GroupModel)
    (frames : bundle.FormCoordinates O g baseChange shift)
    (charts : ∀ b, PrincipalGeometry.BaseFormChart bundle frames b)
    (compareClass : ∀ (a : Principal),
      let Y := bundle.completePrincipalOfBaseFormCharts frames a charts
      c = principalSurfaceClass p cover onto Y.1 Y.2 presentation) :
    (∃ σ : k.HolomorphicLift, FlatInCharts σ) ↔ (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c :=
  flatSplitting_iff_weil_complexODE p cover onto c degree character remakDegree adj τ C
    inverseHol D genus presentation hτ br alt weil azadBiswas ramanathan bundle frames
    (fun a b => PrincipalGeometry.BaseFormChart.complexEquationCharts bundle frames (charts b) a) compareClass

end NonlinearHodge.PaperGeometry.Weil
