import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothPolarizedProducts

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open ProductCorrection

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

/-- Normalize the smooth products by polarized automorphisms and retain
the actual maps relating them to the original products. Both product
coordinates of the new atlas have holomorphic dependence on the base. -/
theorem corrected (D : SmoothProducts H L f) (A : PolarizedAction L C)
    (hd : ∀ i, ∀ s ∈ D.W i, PolarizedDefect A (D.chartProduct i) s) :
    ∃ (P : PolarizedProducts H L f) (g : S.carrier → S.carrier → G.carrier),
      ∀ i, P.U i ⊆ D.U i ∧ g i i = 1 ∧
        ∀ s ∈ P.U i, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ (g i) s ∧
          ∀ y, P.j i s y = D.j i s ((A.act (g i s)).e y) := by
  choose g hg hu using fun i => D.correction A i (hd i)
  choose U hU oU hmem using fun i => mem_nhds_iff.mp (hu i)
  let J := fun i s y => D.j i s ((A.act (g i s)).e y)
  let R := fun i x => (A.act (g i (f x))⁻¹).e (D.r i x)
  have sub (i) : U i ⊆ D.U i := fun s hs => (hU i hs).1
  have ds (i) (s) (hs : s ∈ U i) : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ (g i) s :=
    (hU i hs).2.1
  have dJ (i) (s) (hs : s ∈ U i) (y) :
      ContMDiffAt ((𝓘(ℂ,S.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,X.model) ∞
        (fun z : S.carrier × Y => J i z.1 z.2) (s,y) := (hU i hs).2.2 y
  have dR (i) (x) (hx : f x ∈ U i) : ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,Z) ∞ (R i) x := by
    have a := (ds i _ hx).comp x (realSmooth (D.hf x))
    have b := realSmooth (contMDiff_inv 𝓘(ℂ,G.model) ∞ (g i (f x)))
    exact (actionSmooth A _).comp x ((b.comp x a).prodMk (D.hr i x (sub i hx)))
  have hov (i) (s) (hs : s ∈ U i) (y) : f (J i s y) = s := D.hov i s (sub i hs) _
  have left (i) (s) (hs : s ∈ U i) (y) : R i (J i s y) = y := by
    unfold R
    rw [hov i s hs]
    unfold J
    rw [D.hl i s (sub i hs),← A.mul,inv_mul_cancel,A.one]
  have right (i) (x) (hx : f x ∈ U i) : J i (f x) (R i x) = x := by
    unfold J R
    rw [← A.mul,mul_inv_cancel,A.one,D.hi i x (sub i hx)]
  have lift (i) (s) (hs : s ∈ U i) : FiberLift H L (J i s) := by
    let q : polarizedGroup L := ⟨A.act (g i s),A.lift (g i s)⟩
    exact (D.lift i s (sub i hs)).precomp q
  have hr (i) (x) (hx : f x ∈ U i) : ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,Z) ∞ (R i) x :=
    holomorphicProductInverse (f := f) (j := J i) (r := R i) (oU i)
      (fun a _ => (D.hf a).mdifferentiableAt (by simp)) (dJ i) (dR i)
      (hov i) (left i) (right i) x hx
  exact ⟨⟨D.hf,U,oU,hmem,J,R,dJ,hr,hov,left,right,lift⟩,g,
    fun i => ⟨sub i,hg i,fun s hs => ⟨ds i s hs,fun _ => rfl⟩⟩⟩

end SmoothProducts
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
