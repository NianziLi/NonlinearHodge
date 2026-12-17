import ComplexFiberBundle.Geometry.HodgeVariation.VerticalCharacterFamily
import ComplexFiberBundle.Geometry.HodgeVariation.ModelSliceRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeNormalizedDolbeaultChart

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

/-- Restrict the relative marked coordinates to one value of the
Teichmüller parameter. -/
def centerCurve (b : R.Base) : CurveAtlas (CurveFiber f s) κ where
  e := c b
  cover := by
    let _ := R.top
    exact hc.marked.hol.1 b
  compatible := by
    let _ := R.top
    intro i j x hi hj
    have h₁ := hc.marked.hol.2.2.2 b i j (R.T.c b b,c b i x)
      ((R.T.c b).map_source (R.T.mem b))
      (by simpa only [(R.T.c b).left_inv (R.T.mem b)] using (c b i).map_source hi)
      (by simpa only [(R.T.c b).left_inv (R.T.mem b),(c b i).left_inv hi] using hj)
    have h₂ := h₁.comp (c b i x) (f := fun y => (R.T.c b b,y))
      ((differentiableAt_const _).prodMk differentiableAt_id)
    simpa only [Function.comp_def,(R.T.c b).left_inv (R.T.mem b)] using h₂

omit [T2Space G] [ConnectedSpace G] in
theorem center_curve_compatible (b : R.Base) :
    FramedAtlas.CurveCompatible (hc.centerCurve b) (centralSurface A genus s) := by
  let _ := R.top
  intro i l x hi hl
  refine ⟨hc.surface.smooth b i l x hi hl,?_⟩
  have h₀ := (hc.marked.inverse b i _ ((c b i).map_source hi)).2 l
    (by simpa only [(c b i).left_inv hi,(R.T.c b).left_inv (R.T.mem b)] using hl)
  have h₁ := h₀.comp (c b i x)
    (f := fun y => (R.T.c b b,y)) (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [centerCurve,Function.comp_def,(R.T.c b).left_inv (R.T.mem b)] using h₁

/-- Read the actual flat class on a fixed marked curve in the
normalization specified by the original correspondence at the center. -/
def fixedClass (δ : bundleLabels A genus L s ss) (b : R.Base)
    (y : GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1) :=
  flatValue (character (R.bundleAtlas ss) c (hodgeGroup L) 1
    (R.normalized ss c χ (hc.atCenter ss Hₛ)) ⟨δ,b,y⟩)

theorem fixedClass_reads (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (δ : bundleLabels A genus L s ss) (b : R.Base)
    (y : GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1) :
    reads (H := hodgeGroup L) (k := (1 : G)) σ.adjoint K (LieCharts.ofComplex e L)
      y.val.val (hc.fixedClass ss χ Hₛ δ b y) :=
  hc.marked_read ss χ Hₛ K σ hh ht ⟨δ,b,y⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
