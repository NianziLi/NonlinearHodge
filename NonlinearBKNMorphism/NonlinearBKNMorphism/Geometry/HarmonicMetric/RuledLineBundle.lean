import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineHolomorphic

/-!
# The holomorphic theta-twisted hyperplane bundle

The multiplicative factors act on the scalar fibre by complex-linear
maps. The resulting line bundle is defined over the entire projective
bundle of the family.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "F" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod J J)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

local notation "K" => 𝓘(ℂ,M)
def lineChange (p q : LineIndex S) (y : A.Projective) : ℂ →L[ℂ] ℂ :=
  A.lineFactor p q y • ContinuousLinearMap.id ℂ ℂ

theorem lineChange_apply (p q : LineIndex S) (y : A.Projective) (l : ℂ) :
    A.lineChange p q y l = A.lineFactor p q y * l := rfl

variable [IsManifold J ∞ S]

theorem lineChange_hol (p q : LineIndex S) {y : A.Projective}
    (hp : y ∈ A.lineDomain p) (hq : y ∈ A.lineDomain q) :
    ContMDiffAt K 𝓘(ℂ,ℂ →L[ℂ] ℂ) ∞ (A.lineChange p q) y :=
  (A.lineFactor_hol p q hp hq).smul contMDiffAt_const

/-- Tensor product of the relative hyperplane line and the theta line
from the elliptic direction. -/
def lineCore : VectorBundleCore ℂ A.Projective ℂ (LineIndex S) where
  baseSet := A.lineDomain
  isOpen_baseSet := A.lineDomain_open
  indexAt y := (A.lineDomain_cover y).choose
  mem_baseSet_at y := (A.lineDomain_cover y).choose_spec
  coordChange := A.lineChange
  coordChange_self p y hp l := by rw [lineChange_apply,A.lineFactor_self p hp,one_mul]
  continuousOn_coordChange p q _ h :=
    (A.lineChange_hol p q h.1 h.2).continuousAt.continuousWithinAt
  coordChange_comp p q r y h l := by
    rw [lineChange_apply,lineChange_apply,lineChange_apply,← mul_assoc,
      A.lineFactor_comp p q r h.1.1 h.1.2 h.2]

instance lineCore_hol : A.lineCore.IsContMDiff K ∞ where
  contMDiffOn_coordChange p q _ h := (A.lineChange_hol p q h.1 h.2).contMDiffWithinAt

theorem line_holomorphic : ContMDiffVectorBundle ∞ ℂ A.lineCore.Fiber K := inferInstance

theorem line_local_change (p q : LineIndex S) {y : A.Projective}
    (hp : y ∈ A.lineDomain p) (hq : y ∈ A.lineDomain q) (l : ℂ) :
    (A.lineCore.localTriv p).coordChangeL ℂ (A.lineCore.localTriv q) y l =
      A.lineFactor p q y * l :=
  A.lineCore.localTriv_coordChange_eq p q ⟨hp,hq⟩ l

/-- A homogeneous evaluation identifies the dual of the lifted
tautological line with the actual fibre in the descended bundle. -/
def lineFrame (i s : S) (z : ℂ) (v : F) :
    ℂ →ₗ[ℂ] A.lineCore.Fiber (A.project i s z v) :=
  (A.lineCoeff (A.lineCore.indexAt (A.project i s z v)) i s z v) • LinearMap.id

def lineVector (i s : S) (z : ℂ) (v : F) (l : ℂ) : A.lineCore.TotalSpace :=
  ⟨A.project i s z v,A.lineFrame i s z v l⟩

theorem lineVector_proj (i s : S) (z : ℂ) (v : F) (l : ℂ) :
    (A.lineVector i s z v l).proj = A.project i s z v := rfl

theorem read_lineVector (i s : S) (hi : s ∈ A.U i) (z : ℂ) {v : F} (hv : v ≠ 0)
    {p : LineIndex S} (hp : A.project i s z v ∈ A.lineDomain p) (l : ℂ) :
    A.lineCore.localTriv p (A.lineVector i s z v l) =
      (A.project i s z v,A.lineCoeff p i s z v * l) := by
  let y := A.project i s z v
  let q := A.lineCore.indexAt y
  have hq : y ∈ A.lineDomain q := A.lineCore.mem_baseSet_at y
  apply Prod.ext
  · rfl
  change A.lineFactor q p y * (A.lineCoeff q i s z v * l) = A.lineCoeff p i s z v * l
  rw [← mul_assoc,A.lineCoeff_change hi hv hq hp]

theorem lineFrame_bijective (i s : S) (hi : s ∈ A.U i) (z : ℂ) {v : F} (hv : v ≠ 0) :
    Function.Bijective (A.lineFrame i s z v) := by
  let y := A.project i s z v
  let p := A.lineCore.indexAt y
  have hp : y ∈ A.lineDomain p := A.lineCore.mem_baseSet_at y
  have hn := A.lineCoeff_ne hi hv hp
  constructor
  · intro a b h
    exact mul_left_cancel₀ hn h
  · intro a
    exact ⟨(show ℂ from a) / A.lineCoeff p i s z v,mul_div_cancel₀ _ hn⟩

def lineFrameEquiv (i s : S) (hi : s ∈ A.U i) (z : ℂ) {v : F} (hv : v ≠ 0) :
    ℂ ≃ₗ[ℂ] A.lineCore.Fiber (A.project i s z v) :=
  LinearEquiv.ofBijective _ (A.lineFrame_bijective i s hi z hv)

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled

