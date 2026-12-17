import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothPolarizedProducts
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFamilyPullback
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedPrincipalConverse

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6



open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G S X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "Z" => Coord n


open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling

variable {κ : Type*} {H : TotalLineAtlas X κ} {f : X.carrier → S.carrier}
local notation "C" => complexFrame G


namespace SmoothProducts

/-- Metric data on the original smooth products, before correcting
their dependence on the base. -/
structure Metric (D : SmoothProducts H L f) where
  form : S.carrier → S.carrier → Forms n Y
  family : ∀ i, CscKFamily S.model L (D.U i) (form i)
  compatible : ∀ i l, ∀ s ∈ D.U i ∩ D.U l, ∀ h ∈ polarizedGroup L,
    (∀ y, D.j i s (h.e y) = D.j l s y) → pull h (form i s) = form l s

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
private theorem restrictFamily {U V : Set S.carrier} {η : S.carrier → Forms n Y}
    (h : CscKFamily S.model L U η) (sub : V ⊆ U) :
    CscKFamily S.model L V η := by
  refine ⟨fun s hs => h.kahler s (sub hs),fun s hs => h.polarized s (sub hs),
    fun s hs => h.scalar_eq s (sub hs),fun s hs a => ?_⟩
  apply (h.smooth s (sub hs) a).mono
  exact fun _ hz => ⟨⟨hz.1.1,sub hz.1.2⟩,hz.2⟩

/-- The same metric in the corrected coordinates. -/
theorem correctedMetric (A : PolarizedAction L C)
    {D : SmoothProducts H L f} (m : D.Metric) (P : PolarizedProducts H L f)
    (g : S.carrier → S.carrier → G.carrier)
    (hg : ∀ i, P.U i ⊆ D.U i ∧ g i i = 1 ∧
      ∀ s ∈ P.U i, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ (g i) s ∧
        ∀ y, P.j i s y = D.j i s ((A.act (g i s)).e y)) :
    ∃ m' : RelativeMetric S.model L P.atlas,
      (∀ i s, m'.form i s = pull (A.act (g i s)) (m.form i s)) ∧
      ∀ i, m'.form i i = m.form i i := by
  let η := fun i s => pull (A.act (g i s)) (m.form i s)
  have fam (i) : CscKFamily S.model L (P.U i) (η i) :=
    CscKFamily.polarizedPull A (restrictFamily (m.family i) (hg i).1)
      (P.hU i) (g i) (fun s hs => ((hg i).2.2 s hs).1)
  have comp (i l) (s) (hs : s ∈ P.U i ∩ P.U l) (h : Bihol n Y)
      (hh : h ∈ polarizedGroup L) (e : ∀ y, P.j i s (h.e y) = P.j l s y) :
      pull h (η i s) = η l s := by
    let a := A.act (g i s)
    let b := A.act (g l s)
    have ha : a ∈ polarizedGroup L := A.lift _
    have hb : b ∈ polarizedGroup L := A.lift _
    have eq : ∀ y, D.j i s ((a * h * b⁻¹).e y) = D.j l s y := by
      intro y
      have h' := e (b.e.symm y)
      rw [((hg i).2.2 s hs.1).2,((hg l).2.2 s hs.2).2] at h'
      change D.j i s (a.e (h.e (b.e.symm y))) = D.j l s (b.e (b.e.symm y)) at h'
      rw [Homeomorph.apply_symm_apply] at h'
      exact h'
    have k := m.compatible i l s ⟨(hg i).1 hs.1,(hg l).1 hs.2⟩ (a * h * b⁻¹)
      ((polarizedGroup L).mul_mem ((polarizedGroup L).mul_mem ha hh)
        ((polarizedGroup L).inv_mem hb)) eq
    change pull h (pull a (m.form i s)) = pull b (m.form l s)
    rw [← k,← pull_mul,← pull_mul,inv_mul_cancel_right]
  refine ⟨⟨η,fam,comp⟩,fun _ _ => rfl,fun i => ?_⟩
  change pull (A.act (g i i)) (m.form i i) = _
  rw [(hg i).2.1,show A.act 1 = 1 from bihol_ext A.one,pull_one]

end SmoothProducts
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
