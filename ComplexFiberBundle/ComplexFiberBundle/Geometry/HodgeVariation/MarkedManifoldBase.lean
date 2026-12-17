import ComplexFiberBundle.Geometry.HodgeVariation.RadialDirectMarking
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveFamilyCharts

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective


set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

open ChartedSpace IsManifold

variable {B : Type*} [TopologicalSpace B] {n : ℕ} [ChartedSpace (Coord n) B]
  [IsManifold 𝓘(ℂ,Coord n) 1 B]

private theorem in_chart {x : B} (j : B) (hx : x ∈ (chartAt (Coord n) j).source) :
    ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 (chartAt (Coord n) j) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ j)) hx

/-- Finite-dimensional holomorphic manifold charts as charts for the
analytic families of principal bundles. -/
def manifoldBase (B : Type*) [TopologicalSpace B] (n : ℕ) [ChartedSpace (Coord n) B]
    [IsManifold 𝓘(ℂ,Coord n) 1 B] : ComplexBase B where
  dim _ := n
  c := chartAt (Coord n)
  mem := mem_chart_source _
  change i j z hz hy := by
    have he : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 (chartAt (Coord n) i).symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas _ i)) hz
    exact (contMDiffAt_iff_contDiffAt.mp ((in_chart j hy).comp z he)).differentiableAt (by simp)

theorem base_hol {d : ℕ} (hd : ∀ t, A.baseDimension t = d) {φ : S → B}
    (hφ : let _ := baseCharts A hd
          ContMDiff 𝓘(ℂ,Base d) 𝓘(ℂ,Coord n) 1 φ) :
    ComplexBase.Hol (Common.base A) (manifoldBase B n) φ := by
  let _ := baseCharts A hd
  refine ⟨hφ.continuous,?_⟩
  intro i j z hx hy
  change Coord (A.baseDimension i) at z
  let L := Common.lin (A.baseDimension i)
  let k := (A.localChart i).e.symm ∘ L.symm
  have hs : ContMDiffAt 𝓘(ℂ,Coord (A.baseDimension i)) 𝓘(ℂ,Base d) 1 k z :=
    (base_symm_contMDiffAt A hd i (z := L.symm z) hx).comp z
      L.symm.contDiff.contDiffAt.contMDiffAt
  have ht := (hφ (k z)).comp z hs
  have hu : φ (k z) ∈ (chartAt (Coord n) j).source := hy
  exact (contMDiffAt_iff_contDiffAt.mp ((in_chart j hu).comp (f := φ ∘ k) z ht)).differentiableAt (by simp)

def axes : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv

/-- The smooth atlas for the principal bundle problem on the reference
surface uses its real and imaginary coordinates in that order. -/
def surfaceAtlas {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] (a : ComplexAtlas Z) :
    OrbitDefect.Charts Z (Fin 2 → ℝ) Z where
  c x := (real (chartAt ℂ x)).transHomeomorph axes.toHomeomorph
  cover x := ⟨x,mem_chart_source ℂ x⟩
  change i j z hz hy := by
    let p := real (chartAt ℂ i)
    let q := real (chartAt ℂ j)
    let x := p.symm (axes.symm z)
    have hp : axes.symm z ∈ p.target := hz
    have hx : x ∈ (chartAt ℂ i).source := p.map_target hp
    have hx' : x ∈ (chartAt ℂ j).source := hy
    have hd : ContDiffAt ℝ ∞ (q ∘ p.symm) (p x) :=
      (change_direct hx hx' (a i j x hx hx') (a j i x hx' hx)).smooth
    rw [show p x = axes.symm z from p.right_inv hp] at hd
    exact axes.contDiff.contDiffAt.comp _ (hd.comp z axes.symm.contDiff.contDiffAt)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
