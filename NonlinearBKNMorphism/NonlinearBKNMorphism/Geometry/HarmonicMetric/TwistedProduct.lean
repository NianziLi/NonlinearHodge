import NonlinearBKNMorphism.Geometry.HarmonicMetric.PatchKahler
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatScalar
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatOverlap
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedLineAtlas

/-!
# A cscK form in the polarization on each twisted elliptic ruling

We descend the translation-invariant form times the Fubini–Study form,
using a unitary chart on each side of the projective line. The scalar
formula and the Chern class statement both hold in arbitrary patches.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

set_option maxHeartbeats 900000

theorem product_metric (u : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ om : Forms 2 (Twisted u), Kahler om ∧
    (∀ i z x, x ∈ (patch u i z).dom → om (patch u i z) x = FlatFS.metric a b x) ∧
    ∀ d : Patch 2 (Twisted u), ∀ x ∈ d.dom, scalar (om d) x = 4 / b := by
  let c := fun p : Bool × ℂ => patch u p.1 p.2
  let A := fun _ : Bool × ℂ => FlatFS.metric a b
  have cover : PatchPullback.Covers c := by
    intro y
    obtain ⟨i,z,x,hx,he⟩ := patch_surjective u y
    exact ⟨(i,z),x,hx,he⟩
  have comp : PatchPullback.Compatible c A := by
    rintro ⟨i,z⟩ ⟨j,w⟩ x y hx hy he
    obtain ⟨d,k,hk,hn,heq,hg⟩ := patch_overlap u i j z w x y hx hy he
    refine ⟨FlatFS.changeChart i j d k,heq,FlatFS.holomorphic _ _ _ _ _ hn,hg,?_⟩
    intro v w
    rw [← heq]
    exact FlatFS.overlap _ _ _ _ _ _ hk _ hn _ _
  obtain ⟨om,h,hl,hs⟩ := exists_cscK_of_cover c A cover (fun _ => FlatFS.kahler ha hb)
    comp (4/b) (fun _ x _ => FlatFS.scalar_metric ha hb x)
  exact ⟨om,h,fun i z => hl (i,z),hs⟩

theorem polarized_product (u : ℂ) :
    ∃ om : Forms 2 (Twisted u), Kahler om ∧ InChernClass (polarization u) om ∧
    (∀ i z x, x ∈ (patch u i z).dom → om (patch u i z) x = FlatFS.metric 1 (Real.pi)⁻¹ x) ∧
    ∀ d : Patch 2 (Twisted u), ∀ x ∈ d.dom, scalar (om d) x = 4 * Real.pi := by
  obtain ⟨om,h,hl,hs⟩ := product_metric u (a := 1) (b := (Real.pi)⁻¹)
    zero_lt_one (inv_pos.mpr Real.pi_pos)
  exact ⟨om,h,inChernClass u h hl,hl,by simpa using hs⟩

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

