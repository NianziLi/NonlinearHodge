import ComplexFiberBundle.Geometry.HodgeVariation.MarkedLabelRigidity

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace InCurveCharts

variable {S T U Y κ : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] [TopologicalSpace Y]

def Analytic (d : κ → OpenPartialHomeomorph S ℂ) (c : κ → OpenPartialHomeomorph T ℂ)
    (a : S ≃ₜ T) : Prop :=
  ∀ i j x, x ∈ (d i).source → a x ∈ (c j).source →
    AnalyticAt ℂ ((c j) ∘ a ∘ (d i).symm) (d i x)

def Regular (c : κ → OpenPartialHomeomorph T ℂ) : Prop :=
  (∀ x, ∃ i, x ∈ (c i).source) ∧ Analytic c c (Homeomorph.refl T)

variable {c : κ → OpenPartialHomeomorph T ℂ} {a : S ≃ₜ T}

theorem Regular.pull (hc : Regular c) (a : S ≃ₜ T) :
    Regular (markedCurveCharts a c) ∧
    Analytic (markedCurveCharts a c) c a ∧ Analytic c (markedCurveCharts a c) a.symm := by
  refine ⟨⟨fun x => ?_,?_⟩,?_,?_⟩
  · obtain ⟨i,hi⟩ := hc.1 (a x)
    exact ⟨i,mem_univ _,hi⟩
  · intro i j x hi hj
    have he : (markedCurveCharts a c j) ∘ (Homeomorph.refl S) ∘
        (markedCurveCharts a c i).symm = c j ∘ (Homeomorph.refl T) ∘ (c i).symm := by
      funext z
      change c j (a (a.symm ((c i).symm z))) = _
      rw [a.apply_symm_apply]
      rfl
    rw [he]
    exact hc.2 i j (a x) hi.2 hj.2
  · intro i j x hi hj
    have he : c j ∘ a ∘ (markedCurveCharts a c i).symm =
        c j ∘ (Homeomorph.refl T) ∘ (c i).symm := by
      funext z
      change c j (a (a.symm ((c i).symm z))) = _
      rw [a.apply_symm_apply]
      rfl
    rw [he]
    exact hc.2 i j (a x) hi.2 hj
  · intro i j x hi hj
    have he : (markedCurveCharts a c j) ∘ a.symm ∘ (c i).symm =
        c j ∘ (Homeomorph.refl T) ∘ (c i).symm := by
      funext z
      change c j (a (a.symm ((c i).symm z))) = _
      rw [a.apply_symm_apply]
      rfl
    rw [he]
    have h : a (a.symm x) ∈ (c j).source := hj.2
    rw [a.apply_symm_apply] at h
    exact hc.2 i j x hi h

theorem of_relative {N : ComplexBase Y} {C : Y → κ → OpenPartialHomeomorph T ℂ}
    (hc : RelativeCoordinates N C) (b : Y) : Regular (C b) := by
  refine ⟨hc.1 b,?_⟩
  intro i j x hi hj
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hm : (b,C b i x) ∈ {p : Y × ℂ | p.2 ∈ (C p.1 i).target ∧
      (C p.1 i).symm p.2 ∈ (C p.1 j).source} := by
    refine ⟨(C b i).map_source hi,?_⟩
    change (C b i).symm (C b i x) ∈ (C b j).source
    rw [(C b i).left_inv hi]
    exact hj
  have ev := ((continuous_const (y := b)).prodMk (continuous_id (X := ℂ))).continuousAt
    ((hc.2.2.1 i j).mem_nhds hm)
  filter_upwards [ev] with z hz
  let r := N.c b b
  have he : (N.c b).symm r = b := (N.c b).left_inv (N.mem b)
  have d := hc.2.2.2 b i j (r,z) ((N.c b).map_source (N.mem b))
    (by rw [show (r,z).1 = r from rfl,he]; exact hz.1)
    (by rw [show (r,z).1 = r from rfl,he]; exact hz.2)
  have h : DifferentiableAt ℂ (fun z : ℂ => (r,z)) z :=
    (differentiableAt_const r).prodMk differentiableAt_id
  have h' := d.comp z h
  change DifferentiableAt ℂ
    (fun z => C ((N.c b).symm r) j ((C ((N.c b).symm r) i).symm z)) z at h'
  rw [he] at h'
  exact h'

theorem unique [ChartedSpace SurfaceMarking.Plane U] {o : SurfaceOrientation U}
    [T2Space S] [CompactSpace S] {g : ℕ} (hc : Regular c)
    (hg : HasGenus U g) (h2 : 2 ≤ g) {m : U ≃ₜ S} {n : U ≃ₜ T} {b : S ≃ₜ T}
    (ha : MarkedMaps.Respects o m n a) (hb : MarkedMaps.Respects o m n b)
    (hol : Analytic (markedCurveCharts a c) c b) : b = a := by
  obtain ⟨hs,_,hi⟩ := hc.pull a
  choose i hix using hs.1
  choose j hjx using hc.1
  let _ : ChartedSpace ℂ S := ⟨range (markedCurveCharts a c),
    fun x => markedCurveCharts a c (i x),hix,fun x => ⟨i x,rfl⟩⟩
  let _ : ChartedSpace ℂ T := ⟨range c,fun y => c (j y),hjx,fun y => ⟨j y,rfl⟩⟩
  exact MarkedMaps.unique (fun x y z hx hy => hs.2 (i x) (i y) z hx hy)
    hg h2 m n b a (fun x => hol (i x) (j (b x)) x (hix x) (hjx (b x)))
      (fun y => hi (j y) (i (a.symm y)) y (hjx y) (hix (a.symm y))) hb ha

end InCurveCharts

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
