import ComplexFiberBundle.Geometry.HodgeVariation.RawPrincipalForms
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
open BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E E' Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P S G ι κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {A' : Atlas P E' S G κ} {U : Set B}

namespace Rechart

/-- Product with the identity on the parameter. Both real charts
describe the same points of the fixed total space. -/
def change (B : Type*) [TopologicalSpace B] (A : Atlas P E S G ι)
    (A' : Atlas P E' S G κ) (i : ι) (r : κ) :
    OpenPartialHomeomorph (B × E) (B × E') :=
  (OpenPartialHomeomorph.refl B).prod ((A.c i).symm.trans (A'.c r))

theorem change_smooth (h : SmoothBundleMap A A' id) {i : ι} {r : κ} {q : B × E}
    (hq : q ∈ (change B A A' i r).source) :
    ContDiffAt ℝ ∞ (change B A A' i r) q := by
  have hi : q.2 ∈ (A.c i).target := hq.2.1
  have hr : (A.c i).symm q.2 ∈ (A'.c r).source := hq.2.2
  have hh := h _ i r ((A.c i).map_target hi) hr
  rw [(A.c i).right_inv hi] at hh
  exact contDiffAt_fst.prodMk (hh.comp (f := Prod.snd) q contDiffAt_snd)

variable (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id)

/-- Express one old holomorphic chart on its overlap with a new real chart.
The holomorphic coefficient is unchanged on the smaller target. -/
def moved (i : ι) (r : κ) (C : Patch B F E Z) : Patch B F E' Z where
  c := (change B A' A r i).trans C.c
  first q hq := C.first _ hq.2
  smooth := by
    intro q hq
    exact ((C.smooth.contDiffAt (C.c.open_source.mem_nhds hq.2)).comp q
      (change_smooth h' (i := r) (r := i) hq.1)).contDiffWithinAt
  inverseSmooth := by
    intro q hq
    have hi : C.c.symm q ∈ (change B A A' i r).source := hq.2
    exact ((change_smooth h hi).comp q
      (C.inverseSmooth.contDiffAt (C.c.open_target.mem_nhds hq.1))).contDiffWithinAt
  a := C.a
  hol := C.hol.mono fun _ hq => hq.1

variable {i j : ι} {r s : κ} {C D : Patch B F E Z} {p : P} {b : B}

theorem moved_at (C : Patch B F E Z) (i : ι) (b : B) (hr : p ∈ (A'.c r).source) :
    (moved h h' i r C).c (b,A'.c r p) = C.c (b,A.c i p) := by
  change C.c (b,A.c i ((A'.c r).symm (A'.c r p))) = _
  rw [(A'.c r).left_inv hr]

theorem moved_mem (hr : p ∈ (A'.c r).source) :
    (b,A'.c r p) ∈ (moved h h' i r C).c.source ↔
      p ∈ (A.c i).source ∧ (b,A.c i p) ∈ C.c.source := by
  change ((b ∈ (univ : Set B) ∧ A'.c r p ∈ (A'.c r).target ∧
      (A'.c r).symm (A'.c r p) ∈ (A.c i).source) ∧
      (b,A.c i ((A'.c r).symm (A'.c r p))) ∈ C.c.source) ↔ _
  simp only [mem_univ,(A'.c r).map_source hr,(A'.c r).left_inv hr,true_and]

/-- The point of the total space represented by a holomorphic coordinate. -/
def point (A : Atlas P E S G ι) (i : ι) (C : Patch B F E Z) (z : B × F) : P :=
  (A.c i).symm (C.c.symm z).2

theorem point_at (hi : p ∈ (A.c i).source) (hc : (b,A.c i p) ∈ C.c.source) :
    point A i C (C.c (b,A.c i p)) = p := by
  rw [point,C.c.left_inv hc]
  exact (A.c i).left_inv hi

theorem point_cont (hi : p ∈ (A.c i).source) (hc : (b,A.c i p) ∈ C.c.source) :
    ContinuousAt (point A i C) (C.c (b,A.c i p)) := by
  have ht : (C.c.symm (C.c (b,A.c i p))).2 ∈ (A.c i).target := by
    rw [C.c.left_inv hc]
    exact (A.c i).map_source hi
  exact ((A.c i).symm.continuousAt ht).comp (f := fun z => (C.c.symm z).2)
    (C.c.symm.continuousAt (C.c.map_source hc)).snd

theorem point_near (hi : p ∈ (A.c i).source) (hc : (b,A.c i p) ∈ C.c.source)
    (hr : p ∈ (A'.c r).source) :
    ∀ᶠ z in 𝓝 (C.c (b,A.c i p)), point A i C z ∈ (A'.c r).source :=
  (point_cont hi hc).eventually ((A'.c r).open_source.eventually_mem
    (by rwa [point_at hi hc]))

theorem point_moved {z : B × F} (hz : point A i C z ∈ (A'.c r).source) :
    point A' r (moved h h' i r C) z = point A i C z :=
  (A'.c r).left_inv hz

end Rechart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
open BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E E' Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P S G ι κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {A' : Atlas P E' S G κ} {U : Set B}

namespace Rechart

/-- Preservation of a relative coefficient only uses the two chart
values and the germ of the map between their holomorphic coordinates. -/
theorem transfer {C D : Patch B F E Z} {C' D' : Patch B F E' Z}
    {f : B × E → B × E} {f' : B × E' → B × E'}
    {p : B × E} {p' : B × E'} {L : Z →L[ℂ] Z}
    (h : C.Preserves D f p L) (ha : C'.a = C.a) (hb : D'.a = D.a)
    (hc : C'.c p' = C.c p) (hd : D'.c (f' p') = D.c (f p))
    (he : C'.transition D' f' =ᶠ[𝓝 (C.c p)] C.transition D f) :
    C'.Preserves D' f' p' L := by
  intro v
  rw [ha,hb,hc,hd,he.fderiv_eq]
  exact h v

variable {i j : ι} {r s : κ} {C D : Patch B F E Z} {p : P} {b : B}
    (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id)

theorem overlap (R : Coordinates A U F Z) (hC : C ∈ R.charts i) (hD : D ∈ R.charts j)
    (hr : p ∈ (A'.c r).source) (hs : p ∈ (A'.c s).source)
    (hc : (b,A'.c r p) ∈ (moved h h' i r C).c.source)
    (hd : realChange A' r s (b,A'.c r p) ∈ (moved h h' j s D).c.source) :
    DifferentiableAt ℂ ((moved h h' i r C).transition (moved h h' j s D)
      (realChange A' r s)) ((moved h h' i r C).c (b,A'.c r p)) ∧
    (moved h h' i r C).Preserves (moved h h' j s D) (realChange A' r s)
      (b,A'.c r p) (ContinuousLinearMap.id ℂ Z) := by
  have eq' : realChange A' r s (b,A'.c r p) = (b,A'.c s p) :=
    Prod.ext rfl (congrArg (A'.c s) ((A'.c r).left_inv hr))
  rw [eq'] at hd
  obtain ⟨hi,hi'⟩ := (moved_mem h h' hr).mp hc
  obtain ⟨hj,hj'⟩ := (moved_mem h h' hs).mp hd
  have eq : realChange A i j (b,A.c i p) = (b,A.c j p) :=
    Prod.ext rfl (congrArg (A.c j) ((A.c i).left_inv hi))
  obtain ⟨hu,hv⟩ := R.overlap i j C D hC hD _ hi'
    (by rw [show (A.c i).symm (b,A.c i p).2 = p from (A.c i).left_inv hi]; exact hj)
    (by rwa [eq])
  have he : (moved h h' i r C).transition (moved h h' j s D) (realChange A' r s)
      =ᶠ[𝓝 (C.c (b,A.c i p))] C.transition D (realChange A i j) := by
    filter_upwards [point_near hi hi' hr,point_near hi hi' hs] with z hz hz'
    change (moved h h' j s D).c ((C.c.symm z).1,
      A'.c s (point A' r (moved h h' i r C) z)) =
      D.c ((C.c.symm z).1,A.c j (point A i C z))
    rw [point_moved h h' hz]
    exact moved_at h h' D j _ hz'
  constructor
  · rw [moved_at h h' C i b hr]
    exact hu.congr_of_eventuallyEq he
  · refine transfer (C' := moved h h' i r C) (D' := moved h h' j s D)
      (f' := realChange A' r s) (p' := (b,A'.c r p)) hv rfl rfl (moved_at h h' C i b hr) ?_ he
    rw [eq',eq]
    exact moved_at h h' D j b hs

end Rechart

open Rechart

/-- Pull back every complex patch along every new real chart.
Changes between the resulting coordinates have the old holomorphic germs. -/
def Coordinates.rechart (R : Coordinates A U F Z) (A' : Atlas P E' S G κ)
    (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id) :
    Coordinates A' U F Z where
  op := R.op
  charts r := {C' | ∃ i, ∃ C ∈ R.charts i, C' = moved h h' i r C}
  inside := by
    rintro r _ ⟨i,C,hC,rfl⟩ q hq
    exact ⟨(R.inside i C hC hq.2).1,hq.1.2.1⟩
  cover := by
    rintro r ⟨b,x⟩ ⟨hb,hx⟩
    let p := (A'.c r).symm x
    have hr : p ∈ (A'.c r).source := (A'.c r).map_target hx
    obtain ⟨i,hi⟩ := A.cover p
    obtain ⟨C,hC,hc⟩ := R.cover i (b,A.c i p) ⟨hb,(A.c i).map_source hi⟩
    refine ⟨moved h h' i r C,⟨i,C,hC,rfl⟩,?_⟩
    have hh := (moved_mem h h' (C := C) (i := i) (b := b) hr).mpr ⟨hi,hc⟩
    rwa [show A'.c r p = x from (A'.c r).right_inv hx] at hh
  overlap := by
    rintro r s _ _ ⟨i,C,hC,rfl⟩ ⟨j,D,hD,rfl⟩ ⟨b,x⟩ hc hs hd
    have hx : x ∈ (A'.c r).target := hc.1.2.1
    have hm := Rechart.overlap h h' (b := b) R hC hD ((A'.c r).map_target hx) (s := s)
      (show (A'.c r).symm x ∈ (A'.c s).source from hs)
    rw [(A'.c r).right_inv hx] at hm
    exact hm hc hd

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
