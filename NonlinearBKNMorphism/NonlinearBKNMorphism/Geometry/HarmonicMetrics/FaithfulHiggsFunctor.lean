import NonlinearBKNMorphism.Geometry.HarmonicMetrics.RealizedSimpsonFunctor
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SmoothSimpsonCoefficients
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticSimpsonFamily

/-! Proposition 5.22. The target uses the equivalent operator
description in §5.1, in which the smooth Dolbeault graph and
relatively holomorphic Higgs tensor have zero pseudo-curvature.
Whenever objectwise holomorphic-atlas realizations are supplied,
the very same maps define a functor on those realizations. -/

noncomputable section
open CategoryTheory Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil transition)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
open Siu

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6



variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B)

theorem Reduction.regular {X : ReductiveOfKahlerType B} (R : Reduction X) : R.Regular := by
  let _ := R.p.connected X.connected
  intro x a ha
  exact localAlpha_smooth R.p.G R.K R.U R.split B.S a x
    (X.analyticReductive R.p) R.compact R.smooth ha

open NzLean.NonlinearHarmonicMetrics.Lemma54

/-- Smoothness and relative holomorphicity are checked on the very
same local fields whose curvature is evaluated, in every flat lift. -/
def RegularCoefficients (R : Reduction X) : Prop :=
  let _ := X.analyticAction R.p
  ∀ b x τ α, R.represents b x τ α → ∀ y u,
    let Γ := inducedFamily B.S R.p.G X.Y y (bar (B:=B) (G:=R.p.G) α x) u
    let Φ := inducedFamily B.S R.p.G X.Y y (higgs (B:=B) (G:=R.p.G) α x) u
    ContDiffAt ℝ ∞ (Function.uncurry Γ) (0,0) ∧
    ContDiffAt ℝ ∞ (Function.uncurry Φ) (0,0) ∧
    (∀ w, DifferentiableAt ℂ (Γ w) 0) ∧ (∀ w, DifferentiableAt ℂ (Φ w) 0)

theorem regular_coefficients (R : Reduction X) : RegularCoefficients X R := by
  let _ := X.analyticAction R.p
  rintro b x τ _ ⟨_,_,a,ha,rfl⟩ y u
  have h := smooth_simpson_coefficients R.p.G R.K R.U R.split B.S X.Y a x
    (X.analyticHolomorphic R.p) (R.regular x a ha.1) y u
  obtain ⟨hb,ht⟩ := localSimpsonIdentification R.p.G R.K R.U R.split a x
  rw [hb,ht] at h
  exact h

/-- Each object is equipped with the operators of a genuine G-harmonic
metric. The covering and the Kähler metric of the base can be chosen
simultaneously for the whole category. -/
theorem harmonic_family (B : KahlerBase.{0}) :
    ∃ (ωS : Form B.S) (R : ∀ X : ReductiveOfKahlerType B, Reduction X),
      ∀ X, (R X).ωS = ωS ∧ FromMetric X (R X) := by
  obtain ⟨ωS,h⟩ := analyticSimpsonFamily B
  have hR (X : ReductiveOfKahlerType B) :
      ∃ T : Reduction X, T.ωS = ωS ∧ FromMetric X T := by
    obtain ⟨p⟩ := X.G.analyticPresentation
    obtain ⟨ωY,hK,hdata⟩ := h X p
    exact reduction_exists X p ωS ωY hK hdata
  exact ⟨ωS,fun X => (hR X).choose,fun X => (hR X).choose_spec⟩

/-- The image of X has the Dolbeault operator and Higgs field computed
by the Simpson mechanism using its G-harmonic metric. For every arrow,
the underlying map is exactly the original map on the suspension. -/
theorem nonlinearHodgeFunctor (B : KahlerBase.{0}) :
    ∃ (H : ReductiveOfKahlerType B ⥤ Object B) (A : Sheets B)
      (ωS : Form B.S) (R : ∀ X : ReductiveOfKahlerType B, Reduction X),
      H.Faithful ∧ (∀ X, (R X).ωS = ωS ∧ FromMetric X (R X)) ∧
      (∀ X, RegularCoefficients X (R X)) ∧
      H = simpsonFunctor A R (fun X => (R X).regular) ∧
      ((Realized.realizedFunctor A R (fun X => (R X).regular)).Faithful ∧
        ∀ {X Y : Realized.Endpoint A R (fun X => (R X).regular)} (F : X ⟶ Y) (t : X.base.Total),
          (HiggsMorphisms.Hom.map
            ((Realized.realizedFunctor A R (fun X => (R X).regular)).map F)) (X.model.e t) =
            Y.model.e (F.val.onTotal t)) ∧
      ∃ e : ∀ X, H.obj X = (R X).obj A (R X).regular,
      ∀ {X Y : ReductiveOfKahlerType B} (F : X ⟶ Y) (t : X.Total),
        Hom.map (eqToHom (e X).symm ≫ H.map F ≫ eqToHom (e Y)) t = F.val.onTotal t := by
  obtain ⟨A⟩ := sheets_exist B
  obtain ⟨ωS,R,hR⟩ := harmonic_family B
  exact ⟨simpsonFunctor A R (fun X => (R X).regular),A,ωS,R,inferInstance,hR,
    fun X => regular_coefficients X (R X),rfl,
    Realized.realized_simpson A R (fun X => (R X).regular),fun _ => rfl,fun _ _ => rfl⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
end
