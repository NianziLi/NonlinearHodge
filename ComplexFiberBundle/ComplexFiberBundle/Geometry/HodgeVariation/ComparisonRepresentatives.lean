import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHodgeFamily
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonReadGauge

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
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative


variable {A genus L} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)




/-- The fiber is the preimage of the center inside the ordinary
marked relative Higgs quotient with all smooth bundle types. -/
abbrev Dol := Σ s, (R s).center ss (c s)

abbrev centerFiber (s : S) :=
  centerIndex (R s).N ((R s).bundleAtlas ss) (RadialCoordinates.fiberCharts (c s))
    (hodgeGroup L) 1 (R s).φ (R s).α

/-- Identifying local Dolbeault points uses only their principal
bundles, their complex structures and their Higgs fields. -/
def Represents (s : S) (z : (R s).dolbeault ss (c s))
    (x : (R z.2.1.val).center ss (c z.2.1.val)) : Prop :=
  Same z.2.2.val.val (centerFiber ss R c z.2.1.val x).2.val.val

def Matched : Prop :=
  ∀ s (z : (R s).dolbeault ss (c s)), ∃! x, Represents ss R c s z x

def includePoint (m : Matched ss R c) (s : S) (z : (R s).dolbeault ss (c s)) :
    Dol ss R c :=
  ⟨z.2.1.val,Classical.choose (m s z).exists⟩

theorem includePoint_spec (m : Matched ss R c) (s : S) (z : (R s).dolbeault ss (c s)) :
    Represents ss R c s z (includePoint ss R c m s z).2 :=
  Classical.choose_spec (m s z).exists

variable {Y : ∀ s, bundleLabels A genus L s ss → Type l}
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (RadialCoordinates.fiberCharts (c s) b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (h : ∀ s, (R s).center ss (c s) ≃ FiberSpace L (curveCoordinates A) s)
    (adjoint : Coord (LieCharts.ofComplex e L).dim → Coord (LieCharts.ofComplex e L).dim) (K : Subgroup G)


/-- The given comparison on a single curve uses precisely the
parallel classes of the Chern plus Higgs plus adjoint connection.
This asks for no continuity in the base. -/
def OnEachCurve : Prop :=
  ∀ s (x : (R s).center ss (c s)) (y : FiberSpace L (curveCoordinates A) s),
    h s x = y ↔ reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L)
      (centerFiber ss R c s x).2.val.val (flatValue y)

/-- The injectivity of the fixed-curve Hodge correspondence on
isomorphism classes, expressed for two possibly different smooth
bundle presentations of points on the very same curve. -/
def FiberInjective : Prop :=
  ∀ s (z : (R s).dolbeault ss (c s)) (x : (R z.2.1.val).center ss (c z.2.1.val))
    (q : FlatClass (LieCharts.ofComplex e L) (CurveFiber f z.2.1.val)),
    reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) z.2.2.val.val q →
    reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L)
      (centerFiber ss R c z.2.1.val x).2.val.val q →
    Represents ss R c s z x

/-- A character in the universal marked space records the same
flat class on the fixed smooth surface at all its representatives. -/
def CharacterValues : Prop :=
  ∀ s δ b x b' x', χ s δ b x = χ s δ b' x' →
    ∀ q, reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) x.val.val q ↔
      reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) x'.val.val q

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
