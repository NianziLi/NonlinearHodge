import ComplexFiberBundle.Geometry.KahlerFibrations.FrameVelocity

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
local notation "Z" => Coord n
variable {W : ↥(holFields (Coord n) Y)}

open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open FiberCalculus

namespace VelocityFrames

/-- The infinitesimal change of a linear lift under change of line frame. -/
def change (L : LineAtlas n Y ι) (W : holFields Z Y) (i j : ι) (y : Y) :=
  tangentD ℝ Z ℂ (L.τ i j) y (W.val y) / L.τ i j y

theorem in_patch (L : LineAtlas n Y ι) (W : holFields Z Y)
    {c : Patch n Y} {x : Z} {i j : ι} (hx : x ∈ c.dom)
    (hi : c.param x ∈ L.U i) (hj : c.param x ∈ L.U j) :
    change L W i j (c.param x) =
      fderiv ℂ (L.τ i j ∘ c.param) x (patchField W c x) / L.τ i j (c.param x) := by
  unfold change
  rw [FrameVelocity.scalar_field hx ((L.hol i j c x hx hi hj).differentiableAt (by simp))]

theorem add (L : LineAtlas n Y ι) (W : holFields Z Y)
    {c : Patch n Y} {x : Z} {i j k : ι} (hx : x ∈ c.dom)
    (hi : c.param x ∈ L.U i) (hj : c.param x ∈ L.U j) (hk : c.param x ∈ L.U k) :
    change L W i k (c.param x) = change L W i j (c.param x) + change L W j k (c.param x) := by
  have heq : (fun z => (L.τ j k ∘ c.param) z * (L.τ i j ∘ c.param) z) =ᶠ[𝓝 x]
      L.τ i k ∘ c.param := by
    have hc := (c.hol x hx).continuousAt
    filter_upwards [hc.preimage_mem_nhds ((L.isOpen i).mem_nhds hi),
      hc.preimage_mem_nhds ((L.isOpen j).mem_nhds hj),
      hc.preimage_mem_nhds ((L.isOpen k).mem_nhds hk)] with z ha hb hd
    exact L.cocycle i j k _ ha hb hd
  have hd := heq.fderiv_eq (𝕜 := ℂ)
  have ha := (L.hol i j c x hx hi hj).differentiableAt (by simp)
  have hb := (L.hol j k c x hx hj hk).differentiableAt (by simp)
  rw [fderiv_fun_mul hb ha] at hd
  have he := DFunLike.congr_fun hd (patchField W c x)
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply] at he
  rw [in_patch L W hx hi hk,in_patch L W hx hi hj,in_patch L W hx hj hk,← he,
    ← L.cocycle i j k _ hi hj hk]
  have hn := L.nonzero i j _ hi hj
  have hm := L.nonzero j k _ hj hk
  field_simp

variable [CompactSpace Y] [T2Space Y]

theorem holomorphic (L : LineAtlas n Y ι) (W : holFields Z Y)
    {c : Patch n Y} {x : Z} {i j : ι} (hx : x ∈ c.dom)
    (hi : c.param x ∈ L.U i) (hj : c.param x ∈ L.U j) :
    ContDiffAt ℂ ∞ (change L W i j ∘ c.param) x := by
  obtain ⟨P,hP⟩ := compactHolomorphicFlow W
  have dw : ContDiffAt ℂ ∞ (patchField W c) x := by
    rw [← hP]
    exact (P.hol c).contDiffAt (c.openDom.mem_nhds hx)
  have hf := L.hol i j c x hx hi hj
  have hu := ((hf.fderiv_right (m := ∞) (by simp)).clm_apply dw).div hf (L.nonzero i j _ hi hj)
  apply hu.congr_of_eventuallyEq
  have hc := (c.hol x hx).continuousAt
  filter_upwards [c.openDom.mem_nhds hx,hc.preimage_mem_nhds ((L.isOpen i).mem_nhds hi),
    hc.preimage_mem_nhds ((L.isOpen j).mem_nhds hj)] with z hz ha hb
  exact in_patch L W hz ha hb

/-- A solution on any open refinement gives the coefficients of a lift
in every frame of the original line bundle. -/
theorem extend {I : Type*} {U : I → Set Y} {a : I → ι}
    (hU : ∀ i, IsOpen (U i)) (cov : ∀ y, ∃ i, y ∈ U i) (ha : ∀ i, U i ⊆ L.U (a i))
    (d : I → Y → ℂ)
    (hol : ∀ i, ∀ y ∈ U i, MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) (d i) y)
    (h : ∀ i j, ∀ y ∈ U i ∩ U j, d j y - d i y = change L W (a i) (a j) y) :
    ∃ b, LinearLift L W b := by
  choose m hm using cov
  let b := fun i y => d (m y) y + change L W (a (m y)) i y
  have same (i : ι) (k : I) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom)
      (hi : c.param x ∈ L.U i) (hk : c.param x ∈ U k) :
      b i (c.param x) = d k (c.param x) + change L W (a k) i (c.param x) := by
    unfold b
    rw [add L W hx (ha _ (hm _)) (ha k hk) hi,← h _ _ _ ⟨hm _,hk⟩]
    ring
  refine ⟨b,⟨?_,?_⟩⟩
  · intro i c x hx hi
    let k := m (c.param x)
    have hk : c.param x ∈ U k := hm _
    have hc := (c.hol x hx).continuousAt
    have hn : ∀ᶠ z in 𝓝 x, z ∈ c.dom ∧ c.param z ∈ U k := by
      filter_upwards [c.openDom.mem_nhds hx,hc.preimage_mem_nhds ((hU k).mem_nhds hk)]
        with z hz hzk
      exact ⟨hz,hzk⟩
    have hd : ContDiffAt ℂ ∞ (d k ∘ c.param) x := by
      obtain ⟨D,hD,hopen,hxD⟩ := mem_nhds_iff.mp hn
      have dh : DifferentiableOn ℂ (d k ∘ c.param) D := by
        intro z hz
        have hh := (hol k _ (hD hz).2).comp z (c.hol z (hD hz).1)
        exact (mdifferentiableAt_iff_differentiableAt.mp hh).differentiableWithinAt
      exact (differentiableOn_contDiffOn_complex hopen dh).contDiffAt (hopen.mem_nhds hxD)
    apply (hd.add (holomorphic L W hx (ha k hk) hi)).congr_of_eventuallyEq
    filter_upwards [hn,hc.preimage_mem_nhds ((L.isOpen i).mem_nhds hi)] with z hz hzi
    exact same i k c z hz.1 hzi hz.2
  · intro i j c x hx hi hj
    unfold b
    rw [add L W hx (ha _ (hm _)) hi hj,add_sub_add_left_eq_sub,add_sub_cancel_left,
      in_patch L W hx hi hj,div_mul_cancel₀ _ (L.nonzero i j _ hi hj)]

end VelocityFrames

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
