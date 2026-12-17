import ComplexFiberBundle.Geometry.FlatBundles.UniversalCoverFromPaths
import ComplexFiberBundle.Geometry.FlatBundles.HorizontalHolomorphicMorphisms
import ComplexFiberBundle.Geometry.FlatBundles.DifferentialRiemannHilbert
import ComplexFiberBundle.Analysis.ComplexAnalysis.HolomorphicMapSmooth
import Batteries.Tactic.OpenPrivate

/-! The fiberwise holomorphic flat maps of Li–Sheng, Theorem 3.21. -/

open Filter Set CategoryTheory
open scoped Manifold ContDiff Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections.Lemma320

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {S : ComplexManifold.{u}} (X Y : CompleteBundle S)

open private D realD complexOfI projectedD imageI splitI sourceOf paramLabel paramHol
  fiberHol_iff verticalInSlice projectLift from ComplexFiberBundle.Geometry.FlatBundles.HorizontalHolomorphicMorphisms

/-- Morphisms as specified in the paper. In particular, the differential
in the horizontal-distribution condition is the real one. -/
def FiberwiseFlat (F : X.total.carrier → Y.total.carrier) : Prop :=
  letI := NormedSpace.restrictScalars ℝ ℂ X.total.model
  letI := NormedSpace.restrictScalars ℝ ℂ Y.total.model
  (∀ x, Y.projection.toFun (F x) = X.projection.toFun x) ∧
    ContMDiff 𝓘(ℝ,X.total.model) 𝓘(ℝ,Y.total.model) ∞ F ∧
    (∀ b, MDifferentiable 𝓘(ℂ,X.fiber.model) 𝓘(ℂ,Y.fiber.model)
      (fiberMap (X.trivialization b) (Y.trivialization b) F b)) ∧
    ∀ x (v : S.model), ∃ w : S.model,
      mfderiv 𝓘(ℝ,X.total.model) 𝓘(ℝ,Y.total.model) F x ((X.lift x).val v) =
        (Y.lift (F x)).val w

theorem realSmooth {M N : ComplexManifold.{u}} (m : M ⟶ N) :
    letI := NormedSpace.restrictScalars ℝ ℂ M.model
    letI := NormedSpace.restrictScalars ℝ ℂ N.model
    ContMDiff 𝓘(ℝ,M.model) 𝓘(ℝ,N.model) ∞ m.toFun := by
  let := NormedSpace.restrictScalars ℝ ℂ M.model
  let := NormedSpace.restrictScalars ℝ ℂ N.model
  intro x
  have h := (contMDiffAt_iff.mp (m.contMDiff_infty x)).2
  apply contMDiffAt_iff.mpr
  refine ⟨(m.holomorphic x).continuousAt,?_⟩
  simpa only [mfld_simps] using h.restrict_scalars ℝ

/-- Proposition on morphisms with the actual right inverses of the
bundle objects. The linear argument of Lemma 3.20 works for arbitrary
splittings. It does not require a new choice of local coefficients. -/
theorem homCriterion (F : X.total.carrier → Y.total.carrier) :
    FiberwiseFlat X Y F ↔ ∃ m : X ⟶ Y, m.val.toFun = F := by
  let := NormedSpace.restrictScalars ℝ ℂ X.total.model
  let := NormedSpace.restrictScalars ℝ ℂ Y.total.model
  let f := X.projection
  let g := Y.projection
  have sliceHol (b : S.carrier) (y : X.fiber.carrier) :
      MDifferentiableAt 𝓘(ℂ,X.fiber.model) 𝓘(ℂ,X.total.model)
        (fiberParam (X.trivialization b) b) y :=
    paramHol (X.covers b) (X.inverse b) y
  have onFiber (over : ∀ x, g.toFun (F x) = f.toFun x) (b : S.carrier) :
      MDifferentiable 𝓘(ℂ,X.fiber.model) 𝓘(ℂ,Y.fiber.model)
        (fiberMap (X.trivialization b) (Y.trivialization b) F b) ↔
      MDifferentiable 𝓘(ℂ,X.fiber.model) 𝓘(ℂ,Y.total.model)
        (F ∘ fiberParam (X.trivialization b) b) :=
    fiberHol_iff (V := X.fiber.model) over (X.covers b) (Y.covers b) (Y.forward b) (Y.inverse b)
  constructor
  · rintro ⟨over,sm,fib,hor⟩
    have hF : MDifferentiable 𝓘(ℝ,X.total.model) 𝓘(ℝ,Y.total.model) F :=
      sm.mdifferentiable (by simp)
    have hol : MDifferentiable 𝓘(ℂ,X.total.model) 𝓘(ℂ,Y.total.model) F := by
      intro x
      have vertical (v : X.total.model)
          (hv : D ℂ X.total.model S.model f.toFun x v = 0) :
          D ℝ X.total.model Y.total.model F x (Complex.I • v) =
            Complex.I • D ℝ X.total.model Y.total.model F x v := by
        let b := f.toFun x
        have hx : x ∈ (X.trivialization b).source := sourceOf (X.covers b) rfl
        obtain ⟨w,hw⟩ := verticalInSlice (X.covers b) (f.holomorphic x)
          (X.forward b x hx) (X.inverse b) v hv
        let y := (X.trivialization b x).2
        have hy : fiberParam (X.trivialization b) b y = x := paramLabel hx rfl
        have h := imageI (sliceHol b y) hy (hF x) ((onFiber over b).mp (fib b) y) w
        rw [← hw]
        exact h
      apply complexOfI (hF x)
      exact splitI (D ℝ X.total.model Y.total.model F x) (D ℂ X.total.model S.model f.toFun x)
        (D ℂ Y.total.model S.model g.toFun (F x))
        (fun b => (X.lift x).val b) (fun b => (Y.lift (F x)).val b)
        (projectLift (X := X.total) (S := S) (X.lift x))
        (projectLift (X := Y.total) (S := S) (Y.lift (F x)))
        (fun b => map_smul (X.lift x).val Complex.I b)
        (fun b => map_smul (Y.lift (F x)).val Complex.I b)
        (projectedD (hF x) (f.holomorphic x) (g.holomorphic (F x)) over) (hor x) vertical
    refine ⟨⟨⟨F,hol⟩,over,?_⟩,rfl⟩
    intro x (v : S.model)
    obtain ⟨w,hw⟩ := hor x v
    have hv : (w : S.model) = v := calc
      w = D ℂ Y.total.model S.model g.toFun (F x) ((Y.lift (F x)).val w) :=
        (projectLift (X := Y.total) (S := S) (Y.lift (F x)) w).symm
      _ = D ℂ Y.total.model S.model g.toFun (F x)
          (D ℝ X.total.model Y.total.model F x ((X.lift x).val v)) :=
        congrArg (D ℂ Y.total.model S.model g.toFun (F x)) hw.symm
      _ = D ℂ X.total.model S.model f.toFun x ((X.lift x).val v) :=
        projectedD (hF x) (f.holomorphic x) (g.holomorphic (F x)) over _
      _ = v := projectLift (X := X.total) (S := S) (X.lift x) v
    subst w
    exact (realD (hol x) ((X.lift x).val v)).symm.trans hw
  · rintro ⟨m,hm⟩
    subst F
    refine ⟨m.property.1,realSmooth m.val,?_,?_⟩
    · intro b
      apply (onFiber m.property.1 b).mpr
      exact fun y => (m.val.holomorphic _).comp y (sliceHol b y)
    · exact fun x v => ⟨v,(realD (m.val.holomorphic x) ((X.lift x).val v)).trans
        (m.property.2 x v)⟩

/-- No extra data are introduced on passing to the differential category. -/
def actualHom : (X ⟶ Y) ≃ {F // FiberwiseFlat X Y F} where
  toFun m := ⟨_,(homCriterion X Y _).mpr ⟨m,rfl⟩⟩
  invFun F := ((homCriterion X Y F.val).mp F.property).choose
  left_inv m := CompleteBundle.Hom.ext fun x =>
    congrFun ((homCriterion X Y _).mp ((homCriterion X Y _).mpr ⟨m,rfl⟩)).choose_spec x
  right_inv F := Subtype.ext ((homCriterion X Y F.val).mp F.property).choose_spec

end ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

end
