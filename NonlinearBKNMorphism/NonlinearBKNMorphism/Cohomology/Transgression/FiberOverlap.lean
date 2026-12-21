import NonlinearBKNMorphism.Cohomology.Transgression.FiberProjection
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Changes of vertical coordinates

Over a single base point, overlapping charts of two submersion atlases
give a genuine diffeomorphism between open subsets of the vertical
model, even when the base charts or partitions differ.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ μ' : Measure X} {τ τ' : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    {r : OpenPartialHomeomorph S B} (Q : SubmersionAtlas μ' τ' ν f r)
    (i : Fin P.count) (j : Fin Q.count)

def overlap (y : B) : Set V :=
  {z | (y,z) ∈ ((P.patch i).chart.symm.trans (Q.patch j).chart).source}

def verticalChange (y : B) (z : V) :=
  ((Q.patch j).chart ((P.patch i).chart.symm (y,z))).2

theorem overlap_open (y : B) : IsOpen (P.overlap Q i j y) :=
  ((P.patch i).chart.symm.trans (Q.patch j).chart).open_source.preimage
    (continuous_const.prodMk continuous_id)

theorem verticalChange_smooth (y : B) :
    ContDiffOn ℝ ∞ (P.verticalChange Q i j y) (P.overlap Q i j y) := by
  let c := (P.patch i).chart
  let d := (Q.patch j).chart
  have h : ContDiffOn ℝ ∞ (d ∘ c.symm) (c.symm.trans d).source :=
    contMDiffOn_iff_contDiffOn.mp ((Q.forward j).comp
      ((P.inverse i).mono inter_subset_left) fun _ hz => hz.2)
  exact contDiff_snd.comp_contDiffOn (h.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => hz))

variable {P Q i j} {s : S} {z : V}

theorem chart_verticalChange (hs : s ∈ q.source)
    (hz : z ∈ P.overlap Q i j (q s)) :
    (Q.patch j).chart ((P.patch i).chart.symm (q s,z)) =
      (r s,P.verticalChange Q i j (q s) z) := by
  have hx := P.inverse_projects i hz.1 (q.map_source hs)
  rw [show (q s,z).1 = q s from rfl, q.left_inv hs] at hx
  exact Prod.ext ((Q.projects j _ hz.2).trans (congrArg r hx)) rfl

theorem verticalChange_mem (hs : s ∈ q.source)
    (hz : z ∈ P.overlap Q i j (q s)) :
    P.verticalChange Q i j (q s) z ∈ Q.overlap P j i (r s) := by
  change (r s, P.verticalChange Q i j (q s) z) ∈
    ((Q.patch j).chart.symm.trans (P.patch i).chart).source
  rw [← chart_verticalChange hs hz]
  exact ((P.patch i).chart.symm.trans (Q.patch j).chart).map_source hz

theorem verticalChange_symm (hs : s ∈ q.source)
    (hz : z ∈ P.overlap Q i j (q s)) :
    (Q.patch j).chart.symm (r s,P.verticalChange Q i j (q s) z) =
      (P.patch i).chart.symm (q s,z) := by
  rw [← chart_verticalChange hs hz]
  exact (Q.patch j).chart.left_inv hz.2

theorem verticalChange_leftInv (hs : s ∈ q.source)
    (hz : z ∈ P.overlap Q i j (q s)) :
    Q.verticalChange P j i (r s) (P.verticalChange Q i j (q s) z) = z := by
  exact congrArg Prod.snd ((congrArg (P.patch i).chart (verticalChange_symm hs hz)).trans
    ((P.patch i).chart.right_inv hz.1))

variable (P Q i j)

theorem verticalChange_inj (hs : s ∈ q.source) :
    InjOn (P.verticalChange Q i j (q s)) (P.overlap Q i j (q s)) :=
  fun _ ha _ hb he => (verticalChange_leftInv hs ha).symm.trans
    ((congrArg (Q.verticalChange P j i (r s)) he).trans (verticalChange_leftInv hs hb))

theorem verticalChange_image (hs : s ∈ q.source) (hr : s ∈ r.source) :
    P.verticalChange Q i j (q s) '' (P.overlap Q i j (q s)) = Q.overlap P j i (r s) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact verticalChange_mem hs hw
  · intro hz
    exact ⟨_,verticalChange_mem hr hz,verticalChange_leftInv hr hz⟩

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

