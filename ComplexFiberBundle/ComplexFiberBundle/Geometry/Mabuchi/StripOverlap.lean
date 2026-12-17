import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope
import ComplexFiberBundle.Geometry.Mabuchi.DdcOverlap
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private complexLinearDerivative secondChain diffDerivative from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

variable {c d : Patch n Y} {g : Coord n → Coord n} {p : ℝ × Coord n}

private def stripChange (g : Coord n → Coord n) (p : ℝ × Coord n) := (p.1,g p.2)

private theorem change_first (hg : DifferentiableAt ℝ g p.2) (r : ℝ) (w : Coord n) :
    fderiv ℝ (stripChange g) p (r,w) = (r,fderiv ℝ g p.2 w) := by
  let S := ContinuousLinearMap.snd ℝ ℝ (Coord n)
  let T := ContinuousLinearMap.fst ℝ ℝ (Coord n)
  have h : fderiv ℝ (stripChange g) p = T.prod ((fderiv ℝ g p.2).comp S) :=
    (T.hasFDerivAt.prodMk (hg.hasFDerivAt.comp p S.hasFDerivAt)).fderiv
  rw [h]
  rfl

private theorem change_second (hg : ContDiffAt ℝ ∞ g p.2) (r : ℝ) (w : Coord n) :
    fderiv ℝ (fderiv ℝ (stripChange g)) p (r,w) (r,w) =
      (0,fderiv ℝ (fderiv ℝ g) p.2 w w) := by
  let E := ℝ × Coord n
  let S := ContinuousLinearMap.snd ℝ ℝ (Coord n)
  let P := ContinuousLinearMap.apply ℝ E (r,w)
  let Q := ContinuousLinearMap.apply ℝ (Coord n) w
  have hs : ContDiffAt ℝ ∞ (stripChange g) p :=
    contDiffAt_fst.prodMk (hg.comp p contDiffAt_snd)
  have he : (fun x => fderiv ℝ (stripChange g) x (r,w)) =ᶠ[𝓝 p]
      (fun x => (r,fderiv ℝ g x.2 w)) := by
    have h : ContDiffAt ℝ 1 g p.2 := hg.of_le (by simp)
    filter_upwards [(continuousAt_snd (p := p)).tendsto.eventually (h.eventually (by simp))]
      with q hq
    exact change_first (p := q) (hq.differentiableAt (by simp)) r w
  have h₁ := P.hasFDerivAt.comp p (diffDerivative hs).hasFDerivAt
  have h₂ := (hasFDerivAt_const r p).prodMk
    ((Q.hasFDerivAt.comp p.2 (diffDerivative hg).hasFDerivAt).comp p S.hasFDerivAt)
  have h := h₁.fderiv.symm.trans (he.fderiv_eq.trans h₂.fderiv)
  exact congrArg (fun B : E →L[ℝ] E => B (r,w)) h

private theorem complex_change_second {z : Coord n} (hg : ContDiffAt ℝ ∞ g z)
    (hh : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ g x) (w : Coord n) :
    fderiv ℝ (fderiv ℝ g) z (Complex.I • w) (Complex.I • w) =
      - fderiv ℝ (fderiv ℝ g) z w w := by
  let H := fderiv ℝ (fderiv ℝ g) z
  let J : Coord n →L[ℝ] Coord n := Complex.I • ContinuousLinearMap.id ℝ (Coord n)
  have hd (v : Coord n) : HasFDerivAt (fun y => fderiv ℝ g y v)
      ((ContinuousLinearMap.apply ℝ (Coord n) v).comp H) z :=
    (ContinuousLinearMap.apply ℝ (Coord n) v).hasFDerivAt.comp z
      (diffDerivative hg).hasFDerivAt
  have h₂ (u v : Coord n) : H u (Complex.I • v) = Complex.I • H u v := by
    have he : (fun y => fderiv ℝ g y (Complex.I • v)) =ᶠ[𝓝 z]
        J ∘ (fun y => fderiv ℝ g y v) :=
      hh.mono fun _ hy => complexLinearDerivative hy v
    have h := (hd (Complex.I • v)).fderiv.symm.trans
      (he.fderiv_eq.trans (J.hasFDerivAt.comp z (hd v)).fderiv)
    exact congrArg (fun L : Coord n →L[ℝ] Coord n => L u) h
  have hs (a b : Coord n) : H a b = H b a := hg.isSymmSndFDerivAt (by simp) a b
  change H (Complex.I • w) (Complex.I • w) = - H w w
  rw [h₂,hs _ w,h₂,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem Mixed.congr {F G : ℝ × Coord n → ℝ}
    (h : Mixed Ω c F p) (he : G =ᶠ[𝓝 p] F) : Mixed Ω c G p := by
  unfold Mixed
  rw [he.fderiv.fderiv_eq]
  exact h

/-- On overlaps the two second-order terms of the holomorphic transition
cancel, including in the presence of the time derivatives. -/
theorem mixed_change {F : ℝ × Coord n → ℝ} (hΩ : Kahler Ω) (hz : p.2 ∈ c.dom)
    (hw : g p.2 ∈ d.dom) (hg : DifferentiableAt ℂ g p.2)
    (he : ∀ᶠ x in 𝓝 p.2, c.param x = d.param (g x))
    (hs : ContDiffAt ℝ ∞ F (p.1,g p.2)) (hm : Mixed Ω d F (p.1,g p.2)) :
    ContDiffAt ℝ ∞ (fun q => F (q.1,g q.2)) p ∧ Mixed Ω c (fun q => F (q.1,g q.2)) p := by
  have hh := overlap_holomorphic c d hz hw hg he
  have hgc := contDiffAt_of_eventually_differentiableAt hh
  have ht : ContDiffAt ℝ ∞ (stripChange g) p :=
    contDiffAt_fst.prodMk (hgc.comp p contDiffAt_snd)
  refine ⟨hs.comp p ht,?_⟩
  change Mixed Ω c (F ∘ stripChange g) p
  intro r s w
  have hneg : ((0:ℝ), -fderiv ℝ (fderiv ℝ g) p.2 w w) =
      - ((0:ℝ), fderiv ℝ (fderiv ℝ g) p.2 w w) := by simp
  rw [secondChain F (stripChange g) p hs ht,secondChain F (stripChange g) p hs ht,
    change_first (hgc.differentiableAt (by simp)), change_first (hgc.differentiableAt (by simp)),
    change_second hgc,change_second hgc,complex_change_second hgc hh,hneg,map_neg,
    hΩ.2 c d p.2 g hz hw hg he,complexLinearDerivative hg]
  unfold stripChange
  linarith only [hm r s (fderiv ℝ g p.2 w)]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
