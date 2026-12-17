import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHodgeCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeAllLabels

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


/-- Use the given de Rham Lie charts also for the principal
Dolbeault quotient. The base and group coordinates give one
real model for principal charts of all topological types. -/
abbrev hodgeGroup := (LieCharts.ofComplex e L).dolbeaultCharts

abbrev bundleLabels (ss : SemisimpleGroup G) :=
  SmoothModel.Labels.{u} ((Fin 2 → ℝ) × Coord d) (CurveFiber f s × G)
    (centralSurface A genus s) ((LieCharts.ofComplex e L).complexSemisimple ss)

namespace RadialCoordinates

open SmoothModel

variable {A genus L s} (R : RadialCoordinates A genus L s)
    (ss : SemisimpleGroup G) {κ : Type*}
    (c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)

abbrev bundleAtlas :=
  labelAtlas.{u} (B := R.Base)
    (E := (Fin 2 → ℝ) × Coord d) (ι := CurveFiber f s × G)
    (centralSurface A genus s) (hodgeGroup L) (1 : G)
    ((LieCharts.ofComplex e L).complexSemisimple ss)


abbrev dolbeault := Family R.N (R.bundleAtlas ss)
  (fiberCharts c) (hodgeGroup L) 1 R.φ R.α

abbrev center := Central R.N (R.bundleAtlas ss)
  (fiberCharts c) (hodgeGroup L) 1 R.φ R.α

abbrev plots := sourcePlots R.N (R.bundleAtlas ss)
  (fiberCharts c) (hodgeGroup L) 1 R.φ R.α R.M

variable {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
       Marked.GoodFiber (ℂ × Coord d) (rep δ).A ((fiberCharts c) b)
         (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.center ss c ≃ FiberSpace L (curveCoordinates A) s)

abbrev normalized := readCharacter R.N (R.bundleAtlas ss)
  (fiberCharts c) (hodgeGroup L) 1 R.φ R.α χ Hₛ

abbrev comparison := localMap R.N (R.bundleAtlas ss)
  (fiberCharts c) (hodgeGroup L) 1 R.φ R.α (R.normalized ss c χ Hₛ)

abbrev onCurve := comparisonOn R.N (R.bundleAtlas ss)
  (fiberCharts c) (hodgeGroup L) 1 R.φ R.α (R.normalized ss c χ Hₛ)

theorem center_value :
    R.onCurve ss c χ Hₛ ⟨s,R.N.mem⟩ = Hₛ :=
  comparison_center R.N (R.bundleAtlas ss) (fiberCharts c)
    (hodgeGroup L) 1 R.φ R.α χ Hₛ

/-- The universal character is pulled back by the actual curve
marking and then returned to the de Rham fiber at the moving
point. This identifies the map intrinsically by its flat class. -/
theorem comparison_iff (z : R.dolbeault ss c)
    (y : FiberSpace L (curveCoordinates A) z.2.1.val) :
    y.val = (R.comparison ss c χ Hₛ z).val ↔
      flatValue y = pullClass (LieCharts.ofComplex e L) (R.α z.2.1).symm
        (flatValue (character (R.bundleAtlas ss) (fiberCharts c) (hodgeGroup L)
          1 (R.normalized ss c χ Hₛ)
          (toJoint R.N (R.bundleAtlas ss) (fiberCharts c)
            (hodgeGroup L) 1 R.φ R.α z))) := by
  let u := z.2.1
  let x : Part L A R.N.domain := ⟨y.val,by rw [y.property];exact u.property⟩
  have h := in_marking R.N (R.bundleAtlas ss) (fiberCharts c)
    (hodgeGroup L) 1 R.φ R.α (R.normalized ss c χ Hₛ) z
  rw [← R.formula u y]
  constructor
  · intro hy
    have e : x = R.comparison ss c χ Hₛ z := Subtype.ext hy
    exact congrArg Prod.snd ((congrArg (flatProduct R.N L).τ e).trans h)
  intro hy
  have hb : ((flatProduct R.N L).τ x).1 = u :=
    Subtype.ext (((flatProduct R.N L).base_eq x).trans y.property)
  have e : x = R.comparison ss c χ Hₛ z :=
    (flatProduct R.N L).τ.injective ((Prod.ext hb hy).trans h.symm)
  exact congrArg (fun a : Part L A R.N.domain => a.val) e

end RadialCoordinates

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
