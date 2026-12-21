import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledAtlas
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The descended holomorphic rank-two bundle

A frame at a point of the base curve and a local inverse of the elliptic
cover define an ordinary trivialization over the product. On overlaps the
difference of the lifts is locally a single lattice element. This gives
the holomorphic changes of the actual vector bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ))
local notation "F" => (ℂ × ℂ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The period for the change of elliptic coordinates from a to b. -/
def period (a b : ℂ) (x : Square.Torus) : ℂ := Square.chart b x - Square.chart a x

theorem add_period (a b : ℂ) (x : Square.Torus) :
    Square.chart a x + period a b x = Square.chart b x := add_sub_cancel _ _

theorem period_self (a : ℂ) (x : Square.Torus) : period a a x = 0 := sub_self _

theorem period_add (a b c : ℂ) (x : Square.Torus) :
    period a b x + period b c x = period a c x := by
  unfold period
  abel

theorem period_mem {a b : ℂ} {x : Square.Torus}
    (ha : x ∈ (Square.chart a).source) (hb : x ∈ (Square.chart b).source) :
    period a b x ∈ Square.lattice := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change Square.π (Square.chart b x - Square.chart a x) = 0
  rw [map_sub,Square.chart_right _ hb,Square.chart_right _ ha,sub_self]

theorem period_locally_constant {a b : ℂ} {x : Square.Torus}
    (ha : x ∈ (Square.chart a).source) (hb : x ∈ (Square.chart b).source) :
    ∀ᶠ y in 𝓝 x, period a b y = period a b x := by
  obtain ⟨d,he⟩ := Square.chart_translation b (Square.chart a x)
    (by rwa [Square.chart_right _ ha])
  have hd : ∀ᶠ y in 𝓝 x, period a b y = d := by
    filter_upwards [he.comp_tendsto ((Square.chart a).continuousAt ha),
      (Square.chart a).open_source.eventually_mem ha] with y hy hy'
    change Square.chart b (Square.π (Square.chart a y)) = Square.chart a y + d at hy
    rw [Square.chart_right _ hy'] at hy
    rw [period,hy,add_sub_cancel_left]
  exact hd.mono fun _ h => h.trans hd.self_of_nhds.symm

theorem chart_hol (a : ℂ) {x : Square.Torus} (hx : x ∈ (Square.chart a).source) :
    ContMDiffAt J J ∞ (Square.chart a) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨a,rfl⟩) hx

namespace Atlas

variable (A : Atlas S)

def domain (i : S × ℂ) : Set (S × Square.Torus) :=
  A.U i.1 ×ˢ (Square.chart i.2).source

theorem domain_open (i : S × ℂ) : IsOpen (A.domain i) :=
  (A.isOpen i.1).prod (Square.chart i.2).open_source

def matrix (i j : S × ℂ) (x : S × Square.Torus) : F →L[ℂ] F :=
  (A.change i.1 j.1 (period i.2 j.2 x.2) x.1 (Square.chart i.2 x.2)).toContinuousLinearMap

theorem matrix_apply (i j : S × ℂ) (x : S × Square.Torus) (v : F) :
    A.matrix i j x v =
      A.change i.1 j.1 (period i.2 j.2 x.2) x.1 (Square.chart i.2 x.2) v := rfl

theorem matrix_self (i : S × ℂ) (x : S × Square.Torus) (hx : x ∈ A.domain i) (v : F) :
    A.matrix i i x v = v := by
  rw [matrix_apply,period_self,A.identity _ _ hx.1]

theorem matrix_comp (i j k : S × ℂ) (x : S × Square.Torus)
    (hx : x ∈ A.domain i ∩ A.domain j ∩ A.domain k) (v : F) :
    A.matrix j k x (A.matrix i j x v) = A.matrix i k x v := by
  have he := A.comp i.1 j.1 k.1 x.1 hx.1.1.1 hx.1.2.1 hx.2.1
    _ (period_mem hx.1.1.2 hx.1.2.2) _ (period_mem hx.1.2.2 hx.2.2)
    (Square.chart i.2 x.2) v
  rw [add_period,period_add] at he
  exact he

theorem matrix_germ (i j : S × ℂ) {x : S × Square.Torus}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) :
    ∀ᶠ y in 𝓝 x, ∀ v, A.matrix i j y v =
      A.change i.1 j.1 (period i.2 j.2 x.2) y.1 (Square.chart i.2 y.2) v := by
  filter_upwards [continuousAt_snd.eventually (period_locally_constant hi.2 hj.2)] with y hy
  intro v
  rw [matrix_apply,hy]

theorem matrix_hol_apply (i j : S × ℂ) {x : S × Square.Torus}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) (v : F) :
    ContMDiffAt B 𝓘(ℂ,F) ∞ (fun y => A.matrix i j y v) x := by
  have hf : ContMDiffAt B J ∞ Prod.fst x := contMDiffAt_fst
  have hs : ContMDiffAt B J ∞ Prod.snd x := contMDiffAt_snd
  have hc := hf.prodMk ((chart_hol i.2 hi.2).comp x hs)
  have h := A.hol i.1 j.1 x.1 hi.1 hj.1 _ (period_mem hi.2 hj.2) (Square.chart i.2 x.2) v
  have hc' : ContMDiffAt B 𝓘(ℂ,F) ∞ (fun y : S × Square.Torus =>
      A.change i.1 j.1 (period i.2 j.2 x.2) y.1 (Square.chart i.2 y.2) v) x :=
    ContMDiffAt.comp (g := fun p : S × ℂ =>
      A.change i.1 j.1 (period i.2 j.2 x.2) p.1 p.2 v) x h hc
  exact hc'.congr_of_eventuallyEq ((A.matrix_germ i j hi hj).mono fun _ e => e v)

private theorem hol_columns {L : S × Square.Torus → F →L[ℂ] F} {x : S × Square.Torus}
    (h : ∀ v, ContMDiffAt B 𝓘(ℂ,F) ∞ (fun y => L y v) x) :
    ContMDiffAt B 𝓘(ℂ,F →L[ℂ] F) ∞ L x := by
  let C : F × F →L[ℂ] F →L[ℂ] F :=
    (ContinuousLinearMap.smulRightL ℂ F F (ContinuousLinearMap.fst ℂ ℂ ℂ)).coprod
      (ContinuousLinearMap.smulRightL ℂ F F (ContinuousLinearMap.snd ℂ ℂ ℂ))
  have he : L = C ∘ (fun y => (L y (1,0), L y (0,1))) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    change L y v = v.1 • L y (1,0) + v.2 • L y (0,1)
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [he]
  exact C.contDiff.contDiffAt.comp_contMDiffAt ((h (1,0)).prodMk_space (h (0,1)))

theorem matrix_hol (i j : S × ℂ) {x : S × Square.Torus}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) :
    ContMDiffAt B 𝓘(ℂ,F →L[ℂ] F) ∞ (A.matrix i j) x :=
  hol_columns (A.matrix_hol_apply i j hi hj)

/-- A holomorphic vector bundle on the product with the elliptic curve. -/
def core : VectorBundleCore ℂ (S × Square.Torus) F (S × ℂ) where
  baseSet := A.domain
  isOpen_baseSet := A.domain_open
  indexAt x := (x.1,(Square.covering.surjective x.2).choose)
  mem_baseSet_at x := ⟨A.mem x.1,mem_chart_source ℂ x.2⟩
  coordChange := A.matrix
  coordChange_self := A.matrix_self
  continuousOn_coordChange i j _ hx := (A.matrix_hol i j hx.1 hx.2).continuousAt.continuousWithinAt
  coordChange_comp := A.matrix_comp

instance core_hol : A.core.IsContMDiff B ∞ where
  contMDiffOn_coordChange i j _ h := (A.matrix_hol i j h.1 h.2).contMDiffWithinAt

theorem holomorphic : ContMDiffVectorBundle ∞ F A.core.Fiber B := inferInstance

theorem local_change (i j : S × ℂ) {x : S × Square.Torus}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) (v : F) :
    (A.core.localTriv i).coordChangeL ℂ (A.core.localTriv j) x v =
      A.change i.1 j.1 (period i.2 j.2 x.2) x.1 (Square.chart i.2 x.2) v :=
  A.core.localTriv_coordChange_eq i j ⟨hi,hj⟩ v

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
