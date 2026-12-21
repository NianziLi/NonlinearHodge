import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledAtlasCore
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveSphere
import NonlinearBKNMorphism.Geometry.ParallelTransport.CompactFiberCompleteness

/-!
# The total space of the projective bundle

The sphere bundle is obtained by projectivizing the same changes of
frame as for the rank-two bundle. Local triviality and compactness of
the sphere give properness over the product base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

theorem matrix_oneToOne (i j : S × ℂ) {x : S × Square.Torus}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) : Function.Injective (A.matrix i j x) := by
  have h (v : F) : A.matrix j i x (A.matrix i j x v) = v :=
    (A.matrix_comp _ _ _ _ ⟨⟨hi,hj⟩,hi⟩ v).trans (A.matrix_self i x hi v)
  exact Function.LeftInverse.injective h

/-- The sphere bundle associated to the vector bundle core. -/
def lines : FiberBundleCore (S × ℂ) (S × Square.Torus) Sphere where
  baseSet := A.domain
  isOpen_baseSet := A.domain_open
  indexAt := A.core.indexAt
  mem_baseSet_at := A.core.mem_baseSet_at
  coordChange i j x := act (A.matrix i j x)
  coordChange_self i x h p := by
    rw [act,A.matrix_self i x h,ray_rep]
  continuousOn_coordChange i j p h := by
    have hm := ((A.matrix_hol i j h.1.1 h.1.2).continuousAt.comp
      (continuousAt_fst (p := p)))
    exact (act_continuousAt hm continuousAt_snd
      (A.matrix_oneToOne i j h.1.1 h.1.2)).continuousWithinAt
  coordChange_comp i j k x h p := by
    have hn := (map_ne_zero_iff _ (A.matrix_oneToOne i j h.1.1 h.1.2)).mpr (rep_ne p)
    change act _ (ray (A.matrix i j x (rep p))) = ray (A.matrix i k x (rep p))
    rw [act_ray _ hn,A.matrix_comp i j k x h]

def Projective := A.lines.TotalSpace

instance projectiveTopology : TopologicalSpace A.Projective :=
  inferInstanceAs (TopologicalSpace A.lines.TotalSpace)
instance projectiveMeasurable : MeasurableSpace A.Projective := borel _
instance projectiveBorel : BorelSpace A.Projective := ⟨rfl⟩

def proj : A.Projective → S × Square.Torus := A.lines.proj
def direction (x : A.Projective) : Sphere := (show A.lines.TotalSpace from x).2
def bindLine (x : S × Square.Torus) (p : Sphere) : A.Projective :=
  (show A.lines.TotalSpace from ⟨x,p⟩)

theorem bindLine_proj (x : A.Projective) : A.bindLine (A.proj x) (A.direction x) = x := rfl
theorem proj_bindLine (x : S × Square.Torus) (p : Sphere) :
    A.proj (A.bindLine x p) = x := rfl

def product (i : S × ℂ) : OpenPartialHomeomorph A.Projective ((S × Square.Torus) × Sphere) :=
  (A.lines.localTriv i).toOpenPartialHomeomorph

theorem product_source (i : S × ℂ) (x : A.Projective) :
    x ∈ (A.product i).source ↔ A.proj x ∈ A.domain i := Iff.rfl

theorem product_proj (i : S × ℂ) (x : A.Projective) : (A.product i x).1 = A.proj x := rfl
theorem product_center (x : A.Projective) :
    A.product (A.core.indexAt (A.proj x)) x = (A.proj x,A.direction x) :=
  Prod.ext rfl (A.lines.coordChange_self _ _ (A.core.mem_baseSet_at _) _)

theorem product_change (i j : S × ℂ) {x : S × Square.Torus}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) (p : Sphere) :
    A.product j ((A.product i).symm (x,p)) = (x,act (A.matrix i j x) p) :=
  Prod.ext rfl (A.lines.coordChange_comp i (A.core.indexAt x) j x
    ⟨⟨hi,A.core.mem_baseSet_at x⟩,hj⟩ p)

theorem proj_continuous : Continuous A.proj := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((A.product (A.core.indexAt (A.proj x))).continuousAt
    (show x ∈ (A.product (A.core.indexAt (A.proj x))).source from
      A.core.mem_baseSet_at (A.proj x))).fst

theorem proj_surj : Function.Surjective A.proj :=
  fun x => ⟨A.bindLine x OnePoint.infty,rfl⟩

local instance torusClosed : IsClosed (Square.lattice : Set ℂ) :=
  AddSubgroup.isClosed_of_discreteTopology
local instance torusCompact : CompactSpace Square.Torus := Square.compact

instance projectiveT2 [T2Space S] : T2Space A.Projective := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y h
  by_cases eq : A.proj x = A.proj y
  · let i := A.core.indexAt (A.proj x)
    let e := A.product i
    have hx : x ∈ e.source := A.core.mem_baseSet_at (A.proj x)
    have hy : y ∈ e.source := by
      change A.proj y ∈ A.domain i
      rw [← eq]
      exact A.core.mem_baseSet_at (A.proj x)
    have ne : e x ≠ e y := fun he => h (e.injOn hx hy he)
    exact (e.continuousAt hx).disjoint (disjoint_nhds_nhds.mpr ne) (e.continuousAt hy)
  · exact (A.proj_continuous.tendsto x).disjoint
      (disjoint_nhds_nhds.mpr eq) (A.proj_continuous.tendsto y)

theorem proj_proper [T2Space S] [LocallyCompactSpace S] : IsProperMap A.proj := by
  apply NonlinearHodge.PaperGeometry.ProperHorizontalLift.isProperMap_of_compactFiber
    (Y := Sphere)
  exact fun x => ⟨A.lines.localTriv (A.core.indexAt x),A.core.mem_baseSet_at x⟩

instance projectiveCompact [T2Space S] [CompactSpace S] : CompactSpace A.Projective :=
  isCompact_univ_iff.mp (A.proj_proper.isCompact_preimage isCompact_univ)

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
