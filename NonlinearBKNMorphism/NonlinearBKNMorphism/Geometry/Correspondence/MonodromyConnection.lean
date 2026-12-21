import NonlinearBKNMorphism.Geometry.Correspondence.FlatSplitting
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyDevelopment

/-!
# The smooth flat connection of the monodromy quotient

On each local sheet the vertical coordinate of a horizontal leaf is
constant. Its derivative gives the product splitting in every chart of
the suspension. This proves smoothness and vanishing of curvature for
the same connection as the development of the monodromy quotient.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open Filter Set
namespace NonlinearBKNMorphism.Graphs.Suspension

open ComplexCoordinates Sections Products FlatCoordinates

universe u w v
local instance connRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance connRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}} {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]

namespace CoverAtlas
variable (D : CoverAtlas K B R S) (L : ReductiveOfKahlerType K) [D.ContinuousDeck]

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]

/-- A horizontal leaf is constant in the fiber factor of any local chart
whose sheet contains the point, independently of the chosen representative. -/
theorem chart_horizontal (p : R) (r : S) (z : L.Y.carrier) {x : D.Space L}
    (hx : x ∈ (D.localChart L p r z).source) (v : B) :
    realD (B × L.Y.model) (B × L.Y.model) (D.localChart L p r z) x
      (D.horizontal L x v) =
      (realD B B (chartAt B r) (D.project L x) v,0) := by
  obtain ⟨q,y,rfl⟩ := D.onto L x
  let e := D.localChart L p r z
  let k := chartAt B r
  obtain ⟨γ,hγ⟩ := D.transition L (D.sheet_center q) (show D.π q ∈ D.sheet p from hx.1)
  let a := chartAt L.Y.model z (monodromy L γ y)
  let A := fun t : B => (t,a)
  have he : e ∘ D.leaf L q y =ᶠ[𝓝 (D.π q)] A ∘ k :=
    hγ.mono fun _ ht => congrArg (k.prod (chartAt L.Y.model z)) (ht y)
  have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k (D.π q) :=
    (mdifferentiable_chart (I := 𝓘(ℝ,B)) r).mdifferentiableAt hx.2.1
  have hA : HasFDerivAt A (ContinuousLinearMap.inl ℝ B L.Y.model) (k (D.π q)) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have ha : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) A (k (D.π q)) :=
    mdifferentiableAt_iff_differentiableAt.mpr hA.differentiableAt
  have h₀ : D.leaf L q y (D.π q) = D.point L q y :=
    congrArg (fun t => D.point L t y) (D.center q)
  have hf : ContMDiffAt 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B × L.Y.model) ∞ e
      (D.leaf L q y (D.π q)) := by
    rw [h₀]
    exact contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.localChart_mem L p r z)) hx
  have hd := realD_congr (D := B) (A := B × L.Y.model) he
  rw [realD_comp _ (hf.mdifferentiableAt (by simp))
    ((D.leaf_smooth L q y).mdifferentiableAt (by simp)), realD_comp _ ha hk,
    h₀, realD_model, hA.fderiv] at hd
  rw [D.horizontal_point]
  exact DFunLike.congr_fun hd v

/-- At the center of the preferred chart on the quotient the horizontal
lift is precisely inclusion into the first summand. -/
theorem horizontal_eq_inl (x : D.Space L) (v : B) : D.horizontal L x v = (v,0) := by
  let p := (D.chart_cover L x).choose
  have h : realD (B × L.Y.model) (B × L.Y.model) (chartAt (B × L.Y.model) x) x
      (D.horizontal L x v) =
      (realD B B (chartAt B (D.project L x)) (D.project L x) v,0) :=
    D.chart_horizontal L p (D.project L x) (D.coord L p x)
      (x := x) (mem_chart_source _ x) v
  have hx : realD (B × L.Y.model) (B × L.Y.model) (chartAt (B × L.Y.model) x) x =
      ContinuousLinearMap.id ℝ _ := mfderiv_extChartAt_self (I := 𝓘(ℝ,B × L.Y.model)) (x := x)
  have hs : realD B B (chartAt B (D.project L x)) (D.project L x) =
      ContinuousLinearMap.id ℝ _ := mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := D.project L x)
  rw [hx,hs] at h
  exact h

variable [T2Space S] [SecondCountableTopology S] [Nonempty L.Y.carrier]
    (hs : Function.Surjective D.π)

theorem constant_lifts : HasConstantLifts (D.connection L hs) := by
  intro r x hx
  obtain ⟨p,hp⟩ := D.chart_cover L x
  let y := D.coord L p x
  let c : AdaptedSmooth (D.bundle L hs) x r := {
    a := D.localChart L p r y
    mem := ⟨hp,hx,mem_chart_source _ _⟩
    «over» := fun _ h => ⟨h.2.1,rfl⟩
    forward := contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.localChart_mem L p r y))
    backward := contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.localChart_mem L p r y)) }
  exact ⟨c,fun _ h => D.chart_horizontal L p r y h⟩

/-- The actual smooth connection defined by the suspension. -/
def realConnection : RealConnection B L.Y.model (D.bundle L hs).f :=
  (D.constant_lifts L hs).connection

theorem horizontal_eq : realHorizontal (D.bundle L hs) (D.realConnection L hs) =
    D.connection L hs := rfl

theorem flat : FlatConnection (P := D.bundle L hs) (D.realConnection L hs) :=
  (D.constant_lifts L hs).flat

/-- The complex structure assembled from the horizontal splitting, the base
and the vertical complex structure is the one in the quotient atlas. -/
theorem splitJ_eq (x : D.Space L) (v : B × L.Y.model) :
    splitJ (D.bundle L hs) (D.realConnection L hs) x v = Complex.I • v := by
  let b := realD (B × L.Y.model) B (D.project L) x v
  change Complex.I • (v - D.horizontal L x b) + D.horizontal L x (Complex.I • b) =
    Complex.I • v
  rw [smul_sub, D.horizontal_eq_inl, D.horizontal_eq_inl]
  have hI : Complex.I • (b,(0 : L.Y.model)) = (Complex.I • b,0) := Prod.ext rfl (smul_zero _)
  rw [hI,sub_add_cancel]

end CoverAtlas

namespace PathCover

local instance underlyingReal (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]

/-- The connection on the original diagonal quotient, with the path-class
cover and the real manifolds all determined by the given data. -/
abbrev realConnection := (atlas K).realConnection L (surjective K)

theorem flat : FlatConnection (P := (atlas K).bundle L (surjective K)) (realConnection L) :=
  (atlas K).flat L (surjective K)

theorem splitJ_eq (x : (atlas K).Space L) (v : K.S.model × L.Y.model) :
    splitJ ((atlas K).bundle L (surjective K)) (realConnection L) x v = Complex.I • v :=
  (atlas K).splitJ_eq L (surjective K) x v

end PathCover
end NonlinearBKNMorphism.Graphs.Suspension
